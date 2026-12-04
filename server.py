#!/usr/bin/env python3
"""خزنة المطبخ: خادم بدون أي مكتبات خارجية (Python 3.9+)."""
import hashlib, hmac, json, os, re, secrets, sqlite3, ssl, subprocess, sys, threading, time
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
BAGHDAD = timezone(timedelta(hours=3))
LOCK = threading.Lock()
DB = None

SCHEMA_SQLITE = """
create table if not exists users(id integer primary key, name text unique, role text, salt blob, hash blob,
  active int default 1, fails int default 0, locked real default 0);
create table if not exists sessions(token text primary key, "user" int, expires real);
create table if not exists items(id integer primary key, name text, balance real, min real);
create table if not exists settings(key text primary key, value text);
create table if not exists audit(id integer primary key, "user" int, what text, at real);
create table if not exists voided(code text primary key);
create table if not exists barcodes(code text primary key, item int, pack real);
create table if not exists recipes(id integer primary key, code text, name text, alias text, steps text,
  shelf int, tol real, ing text, active int default 1);
create table if not exists batches(code text primary key, recipe int, grams real, made text, exp text, "user" int, at real, used text);
create table if not exists scans(id integer primary key, code text, "user" int, status text, at real);
"""
# Postgres: جداول التطبيق بمخطط خاص (kitchen) حتى ما تتعارض ويه باقي التطبيقات بقاعدة البيانات الموحدة
SCHEMA_PG = """
create table if not exists users(id serial primary key, name text unique, role text, salt bytea, hash bytea,
  active int default 1, fails int default 0, locked double precision default 0);
create table if not exists sessions(token text primary key, "user" int, expires double precision);
create table if not exists items(id serial primary key, name text, balance double precision, min double precision);
create table if not exists settings(key text primary key, value text);
create table if not exists audit(id serial primary key, "user" int, what text, at double precision);
create table if not exists voided(code text primary key);
create table if not exists barcodes(code text primary key, item int, pack double precision);
create table if not exists recipes(id serial primary key, code text, name text, alias text, steps text,
  shelf int, tol double precision, ing text, active int default 1);
create table if not exists batches(code text primary key, recipe int, grams double precision, made text, exp text, "user" int, at double precision, used text);
create table if not exists scans(id serial primary key, code text, "user" int, status text, at double precision);
create index if not exists scans_code on scans(code)
"""

class Err(Exception):
    def __init__(self, msg, status=400): self.msg, self.status = msg, status

class Result:
    def __init__(self, data, rowcount): self.data, self.rowcount = data, rowcount

class Database:
    """نفس الواجهة لـ SQLite (محلي) و Postgres (إذا موجود DATABASE_URL)."""
    def __init__(self, url=None, path=None):
        self.url, self.path, self.pg, self.conn = url, path, bool(url), None
        self.connect()

    def connect(self):
        if self.pg:
            import psycopg
            from psycopg.rows import dict_row
            schema = os.environ.get("DB_SCHEMA", "kitchen")
            if not re.fullmatch(r"[a-z_][a-z0-9_]*", schema): raise SystemExit("DB_SCHEMA غير صالح")
            self.conn = psycopg.connect(self.url, row_factory=dict_row, connect_timeout=15)
            self.conn.execute(f"create schema if not exists {schema}")
            self.conn.execute(f"set search_path to {schema}")
            for st in SCHEMA_PG.split(";"):
                if st.strip(): self.conn.execute(st)
        else:
            self.conn = sqlite3.connect(self.path, check_same_thread=False)
            self.conn.row_factory = sqlite3.Row
            self.conn.executescript(SCHEMA_SQLITE)
        self.conn.commit()

    def ensure(self):
        """يرجع يتصل إذا انقطع الاتصال بقاعدة البيانات."""
        if not self.pg: return
        try:
            if self.conn.closed or self.conn.broken: raise OSError
            self.conn.execute("select 1"); self.conn.commit()
        except Exception:
            try: self.conn.close()
            except Exception: pass
            self.connect()

    def sql(self, q): return q.replace("%", "%%").replace("?", "%s") if self.pg else q

    def execute(self, q, a=()):
        cur = self.conn.execute(self.sql(q), tuple(a))
        data = None
        if cur.description:
            data = [{k: bytes(v) if isinstance(v, memoryview) else v for k, v in dict(r).items()} for r in cur.fetchall()]
        return Result(data, cur.rowcount)

    def insert(self, q, a=()):
        if self.pg: return self.conn.execute(self.sql(q + " returning id"), tuple(a)).fetchone()["id"]
        return self.conn.execute(q, tuple(a)).lastrowid

    def commit(self): self.conn.commit()
    def rollback(self):
        try: self.conn.rollback()
        except Exception: pass

def init(url=None, path=None):
    global DB
    DB = Database(url, path)

def rows(sql, *a): return DB.execute(sql, a).data or []
def one(sql, *a):
    r = rows(sql, *a)
    return r[0] if r else None
def digest(pin, salt): return hashlib.pbkdf2_hmac("sha256", pin.encode(), salt, 200_000)
def sha(s): return hashlib.sha256(s.encode()).hexdigest()
def today(): return datetime.now(BAGHDAD).date()

def text(d, k, limit=100):
    v = str(d.get(k, "")).strip()
    if not v or len(v) > limit: raise Err("أكمل كل الحقول")
    return v
def num(d, k, low=0.0):
    try: v = float(d.get(k))
    except (TypeError, ValueError): raise Err("اكتب رقم صحيح")
    if not (low <= v <= 1e9): raise Err("الرقم خارج الحدود")
    return v
def ident(v):
    try: return int(v)
    except (TypeError, ValueError): raise Err("بيانات غير صحيحة")
def pin_of(d):
    p = str(d.get("pin", ""))
    if not re.fullmatch(r"[0-9]{6,12}", p): raise Err("رمز الدخول من 6 إلى 12 رقم")
    return p

def new_user(name, role, pin):
    if role not in ("owner", "prep", "cook"): raise Err("دور غير معروف")
    if one("select 1 from users where name=?", name): raise Err("الاسم مستعمل")
    salt = secrets.token_bytes(16)
    DB.execute("insert into users(name,role,salt,hash) values(?,?,?,?)", (name, role, salt, digest(pin, salt)))

DEFAULTS = {"title": "خزنة المطبخ", "warnDays": "3", "sessionHours": "12"}
def settings(): return {**DEFAULTS, **{r["key"]: r["value"] for r in rows("select * from settings")}}
LABELS = {"item": "أضاف مادة", "edititem": "عدّل مادة", "delitem": "حذف مادة", "stockin": "استلم للمخزن", "delbarcode": "حذف باركود",
          "recipe": "حفظ وصفة", "delrecipe": "حذف وصفة", "batch": "أنشأ دفعة", "void": "ألغى دفعة", "user": "أضاف مستخدم",
          "edituser": "عدّل مستخدم", "toggle": "وقّف أو فعّل مستخدم", "resetpin": "غيّر رمز دخول", "savesettings": "غيّر الإعدادات", "export": "نزّل نسخة احتياطية"}

def session(uid):
    t = secrets.token_urlsafe(32)
    DB.execute("insert into sessions values(?,?,?)", (sha(t), uid, time.time() + float(settings()["sessionHours"]) * 3600))
    return t

def login(d):
    u = one("select * from users where name=? and active=1", str(d.get("name", "")).strip())
    if not u: raise Err("الاسم أو الرمز غلط", 401)
    if u["locked"] > time.time(): raise Err("الحساب مقفول 15 دقيقة بسبب محاولات غلط", 429)
    if not hmac.compare_digest(digest(str(d.get("pin", "")), u["salt"]), u["hash"]):
        fails = u["fails"] + 1
        DB.execute("update users set fails=?, locked=? where id=?",
                   (fails % 5, time.time() + 900 if fails >= 5 else 0, u["id"]))
        DB.commit()
        raise Err("الاسم أو الرمز غلط", 401)
    DB.execute("update users set fails=0, locked=0 where id=?", (u["id"],))
    DB.execute("delete from sessions where expires<?", (time.time(),))
    return {"token": session(u["id"]), "name": u["name"], "role": u["role"]}

def api(action, d, token, setup_key):
    if action == "status": return {"setup": not one("select 1 from users"), "title": settings()["title"]}
    if action == "setup":
        if one("select 1 from users"): raise Err("التطبيق متهيئ من قبل", 403)
        if not hmac.compare_digest(str(d.get("key", "")).encode(), setup_key.encode()): raise Err("مفتاح التهيئة غلط", 403)
        new_user(text(d, "name"), "owner", pin_of(d))
        return login(d)
    if action == "login": return login(d)
    me = one("select u.* from sessions s join users u on u.id=s.\"user\" where s.token=? and s.expires>? and u.active=1",
             sha(token), time.time())
    if not me: raise Err("سجّل دخول من جديد", 401)
    def need(*roles):
        if me["role"] not in roles: raise Err("ما عندك صلاحية", 403)

    if action == "logout":
        DB.execute("delete from sessions where token=?", (sha(token),)); return {}
    if action == "scan":
        code = text(d, "code", 60).upper()
        b = one("select b.*, r.alias, r.steps, r.code rcode from batches b join recipes r on r.id=b.recipe where b.code=?", code)
        res = {"code": code}
        if not b: res.update(level="bad", status="كود غير معروف. لا تستعمل الكيس.")
        elif one("select 1 from voided where code=?", code): res.update(level="bad", status="الكيس ملغى من الإدارة. لا تستعمله.")
        elif b["exp"] < str(today()): res.update(level="bad", status="الكيس منتهي الصلاحية. لا تستعمله.")
        else:
            seen = one("select 1 from scans where code=? and status like 'الكيس%صالح%'", code) or \
                   one("select 1 from scans where code=? and status like 'انتبه%'", code)
            res.update(level="warn" if seen else "ok", status="انتبه، هذا الكيس ممسوح قبل" if seen else "الكيس صالح",
                       alias=b["alias"], rcode=b["rcode"], grams=b["grams"], exp=b["exp"], steps=b["steps"])
        DB.execute("insert into scans(code,\"user\",status,at) values(?,?,?,?)", (code, me["id"], res["status"], time.time()))
        return res
    if action == "recipes":
        need("owner", "prep")
        return {"recipes": [{**r, "ing": json.loads(r["ing"])} for r in rows("select * from recipes where active=1 order by code")],
                "items": rows("select * from items order by name"),
                "barcodes": rows("select * from barcodes")}
    if action == "batch":
        need("owner", "prep")
        r = one("select * from recipes where id=? and active=1", d.get("recipe"))
        if not r: raise Err("اختار وصفة")
        mult, ing, weights = num(d, "mult", 0.01), json.loads(r["ing"]), d.get("weights")
        if not isinstance(weights, list) or len(weights) != len(ing): raise Err("أوزن كل المواد")
        total, used = 0.0, []
        for x, w in zip(ing, weights):
            a = num({"w": w}, "w", 0.001); t = x["g"] * mult
            it = one("select * from items where id=?", x["item"])
            if not it: raise Err("مادة بالوصفة محذوفة")
            if abs(a - t) > t * r["tol"] / 100 + 1e-9: raise Err("وزن " + it["name"] + " خارج السماحية")
            if DB.execute("update items set balance=balance-? where id=? and balance>=?", (a, x["item"], a)).rowcount != 1:
                raise Err("رصيد " + it["name"] + " ما يكفي")
            total += a; used.append({"item": x["item"], "g": a})
        made = today(); exp = made + timedelta(days=r["shelf"])
        code = f"{r['code'].replace('-', '')}-{made:%y%m%d}-{secrets.token_hex(3).upper()}"
        DB.execute("insert into batches values(?,?,?,?,?,?,?,?)", (code, r["id"], total, str(made), str(exp), me["id"], time.time(), json.dumps(used)))
        return {"code": code, "alias": r["alias"], "grams": total, "made": str(made), "exp": str(exp)}
    if action == "batches":
        need("owner", "prep")
        return {"batches": rows("select b.code,b.grams,b.made,b.exp,r.alias,(v.code is not null) voided from batches b join recipes r on r.id=b.recipe left join voided v on v.code=b.code order by at desc limit 100")}
    need("owner")
    if action == "item":
        DB.execute("insert into items(name,balance,min) values(?,?,?)", (text(d, "name"), num(d, "balance"), num(d, "min"))); return {}
    if action == "stockin":
        pack, count = num(d, "pack", 0.001), num(d, "count", 0.001)
        code = str(d.get("barcode") or "").strip()[:80]
        known = one("select * from barcodes where code=?", code) if code else None
        item = ident(d["id"]) if d.get("id") else (known and known["item"])
        if known and known["item"] != item: raise Err("هذا الباركود يخص مادة ثانية")
        if item:
            if DB.execute("update items set balance=balance+? where id=?", (pack * count, item)).rowcount != 1: raise Err("المادة ما موجودة")
        else:
            item = DB.insert("insert into items(name,balance,min) values(?,?,?)", (text(d, "name"), pack * count, num(d, "min")))
        if code: DB.execute("insert into barcodes values(?,?,?) on conflict(code) do update set item=excluded.item, pack=excluded.pack", (code, item, pack))
        return {"added": pack * count}
    if action == "recipe":
        code = text(d, "code", 10).upper()
        if not re.fullmatch(r"[A-Z0-9-]{2,10}", code): raise Err("الكود حروف إنكليزية وأرقام فقط")
        if one("select 1 from recipes where code=? and active=1 and id<>?", code, ident(d["id"]) if d.get("id") else -1): raise Err("الكود مستعمل")
        ing = []
        for x in d.get("ing") or []:
            if not one("select 1 from items where id=?", x.get("item")): raise Err("اختار المادة")
            ing.append({"item": int(x["item"]), "g": num(x, "g", 0.001)})
        if not ing: raise Err("ضيف مادة وحدة على الأقل")
        vals = (code, text(d, "name"), text(d, "alias"), text(d, "steps", 3000), int(num(d, "shelf", 1)), num(d, "tol"), json.dumps(ing))
        if d.get("id"): DB.execute("update recipes set code=?,name=?,alias=?,steps=?,shelf=?,tol=?,ing=? where id=?", vals + (d["id"],))
        else: DB.execute("insert into recipes(code,name,alias,steps,shelf,tol,ing) values(?,?,?,?,?,?,?)", vals)
        return {}
    if action == "delrecipe":
        DB.execute("update recipes set active=0 where id=?", (d.get("id"),)); return {}
    if action == "dashboard":
        s, now = settings(), today()
        soon = str(now + timedelta(days=int(float(s["warnDays"]))))
        start = datetime.combine(now, datetime.min.time(), BAGHDAD).timestamp()
        live = "from batches b join recipes r on r.id=b.recipe where b.code not in (select code from voided)"
        count = lambda sql, *a: one("select count(*) n " + sql, *a)["n"]
        return {"stats": {"items": count("from items"), "recipes": count("from recipes where active=1"),
                          "users": count("from users where active=1"), "valid": count(live + " and b.exp>=?", str(now)),
                          "scans": count("from scans where at>=?", start),
                          "rejected": count("from scans where at>=? and (status like 'كود غير%' or status like 'الكيس منتهي%' or status like 'الكيس ملغى%')", start)},
                "low": rows("select name,balance from items where balance<=min order by name"),
                "expiring": rows("select b.code,b.exp,r.alias " + live + " and b.exp>=? and b.exp<=? order by b.exp limit 20", str(now), soon)}
    if action == "edititem":
        if DB.execute("update items set name=?,balance=?,min=? where id=?", (text(d, "name"), num(d, "balance"), num(d, "min"), d.get("id"))).rowcount != 1:
            raise Err("المادة ما موجودة")
        return {}
    if action == "delitem":
        d["id"] = ident(d.get("id"))
        for r in rows("select name,ing from recipes where active=1"):
            if any(int(x["item"]) == d["id"] for x in json.loads(r["ing"])): raise Err("المادة مستعملة بوصفة: " + r["name"])
        DB.execute("delete from items where id=?", (d.get("id"),)); DB.execute("delete from barcodes where item=?", (d.get("id"),)); return {}
    if action == "delbarcode":
        DB.execute("delete from barcodes where code=?", (d.get("code"),)); return {}
    if action == "void":
        if not one("select 1 from batches where code=?", d.get("code")): raise Err("الدفعة ما موجودة")
        DB.execute("insert into voided values(?) on conflict do nothing", (d["code"],)); return {}
    if action == "edituser":
        u, name, role = one("select * from users where id=?", d.get("id")), text(d, "name"), d.get("role")
        if not u or role not in ("owner", "prep", "cook"): raise Err("بيانات غير صحيحة")
        if u["id"] == me["id"] and role != "owner": raise Err("ما تگدر تنزّل صلاحية حسابك")
        if one("select 1 from users where name=? and id<>?", name, u["id"]): raise Err("الاسم مستعمل")
        DB.execute("update users set name=?,role=? where id=?", (name, role, u["id"]))
        if u["id"] != me["id"]: DB.execute("delete from sessions where \"user\"=?", (u["id"],))
        return {}
    if action == "settings": return settings()
    if action == "savesettings":
        new = {"title": text(d, "title", 40), "warnDays": str(int(num(d, "warnDays"))), "sessionHours": str(num(d, "sessionHours", 1))}
        if float(new["sessionHours"]) > 720: raise Err("مدة الجلسة أقصاها 720 ساعة")
        if float(new["warnDays"]) > 365: raise Err("أيام التنبيه أقصاها 365")
        for kv in new.items(): DB.execute("insert into settings values(?,?) on conflict(key) do update set value=excluded.value", kv)
        return {}
    if action == "export":
        out = {t: rows("select * from " + t) for t in ("items", "barcodes", "recipes", "settings", "scans", "audit", "voided")}
        out["batches"] = rows("select * from batches")
        out["users"] = rows("select id,name,role,active from users")
        return out
    if action == "audit":
        return {"audit": rows("select a.what,a.at,u.name from audit a join users u on u.id=a.\"user\" order by a.id desc limit 200")}
    if action == "users": return {"users": rows("select id,name,role,active from users order by id")}
    if action == "user":
        new_user(text(d, "name"), d.get("role"), pin_of(d)); return {}
    if action in ("toggle", "resetpin"):
        u = one("select * from users where id=?", d.get("id"))
        if not u: raise Err("المستخدم ما موجود")
        if action == "toggle":
            if u["id"] == me["id"]: raise Err("ما تگدر توقف حسابك")
            DB.execute("update users set active=1-active where id=?", (u["id"],))
        else:
            salt = secrets.token_bytes(16)
            DB.execute("update users set salt=?,hash=?,fails=0,locked=0 where id=?", (salt, digest(pin_of(d), salt), u["id"]))
        DB.execute("delete from sessions where \"user\"=?", (u["id"],)); return {}
    if action == "log":
        return {"log": rows("select s.code,s.status,s.at,u.name from scans s join users u on u.id=s.\"user\" order by s.id desc limit 200")}
    raise Err("طلب غير معروف", 404)

class H(BaseHTTPRequestHandler):
    setup_key = ""
    def send(self, status, body, kind="application/json; charset=utf-8"):
        self.send_response(status)
        for k, v in (("Content-Type", kind), ("Content-Length", str(len(body))), ("Cache-Control", "no-store"),
                     ("X-Content-Type-Options", "nosniff"), ("X-Frame-Options", "DENY")):
            self.send_header(k, v)
        self.end_headers(); self.wfile.write(body)
    def do_GET(self):
        p = self.path.split("?")[0]
        if p == "/healthz": return self.send(200, b'{"ok":true}')
        if p != "/": return self.send(404, b"{}")
        self.send(200, (HERE / "index.html").read_bytes(), "text/html; charset=utf-8")
    def do_POST(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            if not self.path.startswith("/api/") or not 0 <= n <= 50_000: raise Err("طلب غير صالح")
            d = json.loads(self.rfile.read(n) or b"{}")
            if not isinstance(d, dict): raise Err("طلب غير صالح")
            token = self.headers.get("Authorization", "").removeprefix("Bearer ")
            with LOCK:
                try:
                    DB.ensure()
                    action = self.path[5:]
                    who = one("select \"user\" from sessions where token=?", sha(token))
                    out = api(action, d, token, self.setup_key)
                    if action in LABELS:
                        if who:
                            detail = str(d.get("name") or d.get("code") or "")[:60]
                            DB.execute("insert into audit(\"user\",what,at) values(?,?,?)", (who["user"], (LABELS[action] + " " + detail).strip(), time.time()))
                    DB.commit()
                except BaseException:
                    DB.rollback(); raise
            status = 200
        except Err as e: status, out = e.status, {"error": e.msg}
        except Exception as e:
            print("error:", repr(e)); status, out = 400, {"error": "صار خطأ، تأكد من البيانات"}
        self.send(status, json.dumps(out, ensure_ascii=False).encode())

if __name__ == "__main__":
    init(os.environ.get("DATABASE_URL") or None, os.environ.get("DB_PATH", str(HERE / "kitchen.db")))
    print("قاعدة البيانات:", "Postgres" if DB.pg else "SQLite", flush=True)
    H.setup_key = os.environ.get("SETUP_KEY") or secrets.token_hex(4)
    port = int(os.environ.get("PORT", 8000))
    if not one("select 1 from users"): print("مفتاح التهيئة (Setup key):", H.setup_key, flush=True)
    print(f"يشتغل على المنفذ {port}", flush=True)
    srv = ThreadingHTTPServer(("0.0.0.0", port), H)
    if "--https" in sys.argv:
        cert, key = HERE / "cert.pem", HERE / "key.pem"
        if not (cert.exists() and key.exists()):
            subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "365",
                            "-subj", "/CN=kitchen", "-keyout", str(key), "-out", str(cert)], check=True)
        ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); ctx.load_cert_chain(cert, key)
        srv.socket = ctx.wrap_socket(srv.socket, server_side=True)
        print("https مفعّل: افتح https://IP-الحاسبة:%d" % port, flush=True)
    srv.serve_forever()
