import tkinter as tk
import math
import random
import time
import ctypes


W, H        = 1152, 864
GRAV        = 0.6
REST        = 0.45
FRICTION    = 0.85
BREAK_SPEED = 38
DETACH_DIST = 120
SPRING      = 0.80
REATTACH_R  = 12
REATTACH_K  = 0.22
SCROLL_STEP = 0.14
HOLD_SECS   = 1.2
BODY_R      = 46
ARM_LEN     = 70
ARM_DX, ARM_DY = 0.8, 0.6
KEY         = "#010101"

UPRIGHT_K    = 0.004
GROUND_DAMP  = 0.85
AIR_DAMP     = 0.985
BOUNCE_MIN   = 4

RIGHTING_ANGLE  = 0.20
RIGHTING_BOUNCE = 10.0
RIGHTING_SPIN   = 28.0
HANDSTAND_ANGLE = 0.0
HAND_BOUNCE     = 12.0

HEAD_LAG     = 0.6
HEAD_SPRING  = 0.92
FLING_MIN    = 8
FLING        = 1.8
MAX_THROW    = 60

HAND_R       = 12
HEAD_R       = 26
HAND_STOP    = 1.0

CORD_W0     = 14
CORD_LIFE   = 5.0
CORD_MAX    = 340

GREEN, GREEN_D = "#4bb82e", "#2b7d1a"
GREY, GREY_L   = "#9d9d9d", "#c9c9c9"
WHITE, PUPIL   = "#ffffff", "#111111"
MOUTH          = "#3a3a3a"
FLESH, FLESH_D, FLESH_HI = "#b3202a", "#4a0707", "#ff8080"
BLOOD, BLOOD_STUMP = "#8b0000", "#5e0000"


def rot(x, y, a):
    c, s = math.cos(a), math.sin(a)
    return x * c - y * s, x * s + y * c


def wrap(a):
    return (a + math.pi) % (2 * math.pi) - math.pi


def clamp(v, lo, hi):
    return max(lo, min(hi, v))


def ellipse(cx, cy, rx, ry, a, n=28):
    pts = []
    for i in range(n):
        t = 2 * math.pi * i / n
        x, y = rot(rx * math.cos(t), ry * math.sin(t), a)
        pts += [cx + x, cy + y]
    return pts


def work_area(sw, sh):
    try:
        from ctypes import wintypes
        rect = wintypes.RECT()
        SPI_GETWORKAREA = 0x0030
        ctypes.windll.user32.SystemParametersInfoW(SPI_GETWORKAREA, 0, ctypes.byref(rect), 0)
        return rect.left, rect.top, rect.right, rect.bottom
    except Exception:
        return 0, 0, sw, sh


class Obj:
    def __init__(self, x, y):
        self.x, self.y = x, y
        self.vx = self.vy = 0.0
        self.ang = self.av = 0.0


class Limb(Obj):
    def __init__(self, name):
        super().__init__(0, 0)
        self.name = name
        self.attached = True
        self.s = [0.0, 0.0]
        self.cord = None
        self.rel = 0.0
        self.outside = False


class Gilla:
    def __init__(self, root):
        self.root = root
        root.title("Kick the Gilla")
        root.geometry(f"{W}x{H}+100+60")
        root.resizable(True, True)
        root.minsize(480, 360)
        root.bind("<Escape>", lambda e: root.destroy())
        root.bind("<KeyPress-r>", self.on_r)
        root.bind("<KeyPress-R>", self.on_r)
        root.bind("<KeyPress-g>", self.on_g)
        root.bind("<KeyPress-G>", self.on_g)
        root.bind("<KeyPress-e>", self.on_e)
        root.bind("<KeyPress-E>", self.on_e)
        root.bind("<space>", self.on_jump)
        root.bind_all("<MouseWheel>", self.on_wheel)
        root.bind_all("<Button-4>", lambda e: self.scroll(+1))
        root.bind_all("<Button-5>", lambda e: self.scroll(-1))

        self.cv = tk.Canvas(root, width=W, height=H, bg="#cfe9ff", highlightthickness=0)
        self.fur_color = random.choice(["#4bb82e", "#80512e", "#b66b38", "#dddddd", "#25252b", "#477ac1", "#aa60b5", "#dfaa34", "#b44a4a", "#55b5a5"])
        rgb = [int(self.fur_color[i:i+2], 16) for i in (1, 3, 5)]
        self.fur_shadow = "#{:02x}{:02x}{:02x}".format(*(int(c * .62) for c in rgb))
        self.holes = []
        self.half_escaped = [False, False]
        self.half_break_speed = 32.0
        self.exploded = set()
        self.regen_stage = {}
        self.join_start = None
        self.join_from = None
        self.join_duration = 3.0
        self.split_start = None
        self.split_done = False
        self.halves = None
        self.split_duration = 5.0
        self.split_amount = 0.0
        self.walk_phase = 0.0
        self.walk_direction = 0
        self.walk_until = 0.0
        self.righting_stable = 0
        self.righting_bounced = False
        self.righting_cooldown = 0
        self.jump_ready = True
        self.window_hits = 0
        self.window_shattered = False
        self.impact_cooldown = 0.0
        self.glass_shards = []
        self.previous_window_position = None
        self.cv.pack(fill="both", expand=True)
        self.bind_input(self.cv)

        root.update()
        self.sw, self.sh = root.winfo_screenwidth(), root.winfo_screenheight()
        self.work = work_area(self.sw, self.sh)
        wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
        self.pwx, self.pwy = wx, wy

        self.body = Obj(wx + W / 2, wy + H / 2)
        self.limbs = {n: Limb(n) for n in ("head", "L", "R")}
        self.parts = []
        self.blood_trails = []
        self.glass_motion = []
        self.roam = False
        self.hole = None
        self.grab = None
        self.mouse = (0, 0)
        self.throw = (0, 0)
        self.last_motion = 0.0
        self.reattaching = False
        self.rotating = None
        self.rot_base = 0.0
        self.hold_until = 0.0
        self.grounded = False
        self.hand_bounce_active = False

        self.roam_win = tk.Toplevel(root)
        self.roam_win.overrideredirect(True)
        self.roam_win.attributes("-topmost", True)
        self.roam_win.attributes("-transparentcolor", KEY)
        self.roam_win.geometry(f"{self.sw}x{self.sh}+0+0")
        self.roam_cv = tk.Canvas(self.roam_win, width=self.sw, height=self.sh,
                                 bg=KEY, highlightthickness=0)
        self.roam_cv.pack()
        self.bind_input(self.roam_cv)
        self.roam_win.withdraw()


        self.parts_win = tk.Toplevel(root)
        self.parts_win.overrideredirect(True)
        self.parts_win.attributes("-topmost", True)
        self.parts_win.attributes("-transparentcolor", KEY)
        self.parts_win.geometry(f"{self.sw}x{self.sh}+0+0")
        self.parts_cv = tk.Canvas(self.parts_win, width=self.sw, height=self.sh,
                                  bg=KEY, highlightthickness=0)
        self.parts_cv.pack()
        self.bind_input(self.parts_cv)
        self.parts_win.withdraw()

        self.crush_debris = []
        self.characters = []
        self.active_character = 0
        self._multi_render = False
        self._multi_sim = False
        self.characters.append(self.capture_character())
        root.bind("<KeyPress-t>", self.spawn_gilla)
        root.bind("<KeyPress-T>", self.spawn_gilla)
        root.bind("<KeyPress-x>", self.delete_selected_gilla)
        root.bind("<KeyPress-X>", self.delete_selected_gilla)
        self.loop()


    CHARACTER_FIELDS = (
        "body", "limbs", "fur_color", "fur_shadow", "half_escaped",
        "exploded", "regen_stage", "join_start", "join_from",
        "split_start", "split_done", "halves", "split_amount",
        "walk_phase", "walk_direction", "walk_until", "righting_stable",
        "righting_bounced", "righting_cooldown", "jump_ready", "roam",
        "hole", "grab", "mouse", "throw", "last_motion", "reattaching",
        "rotating", "rot_base", "hold_until", "grounded", "hand_bounce_active"
    )

    def capture_character(self):
        return {name: getattr(self, name) for name in self.CHARACTER_FIELDS}

    def load_character(self, index):
        for name, value in self.characters[index].items():
            setattr(self, name, value)

    def save_character(self, index):
        self.characters[index] = self.capture_character()

    def spawn_gilla(self, event=None):
        if self.characters and self.active_character >= 0:
            self.save_character(self.active_character)
        palette = ["#4bb82e", "#80512e", "#b66b38", "#dddddd", "#25252b",
                   "#477ac1", "#aa60b5", "#dfaa34", "#b44a4a", "#55b5a5"]
        existing = {c["fur_color"] for c in self.characters}
        choices = [c for c in palette if c not in existing] or palette
        self.fur_color = random.choice(choices)
        rgb = [int(self.fur_color[i:i+2], 16) for i in (1, 3, 5)]
        self.fur_shadow = "#{:02x}{:02x}{:02x}".format(*(int(c*.62) for c in rgb))
        left, top, right, bottom = self.window_bounds()
        self.body = Obj(random.uniform(left+100, right-100), top+100)
        self.limbs = {n: Limb(n) for n in ("head", "L", "R")}
        self.half_escaped = [False, False]
        self.exploded = set()
        self.regen_stage = {}
        self.join_start = self.join_from = self.split_start = None
        self.split_done = False
        self.halves = None
        self.split_amount = 0.
        self.walk_phase = self.walk_until = 0.
        self.walk_direction = self.righting_stable = self.righting_cooldown = 0
        self.righting_bounced = False
        self.jump_ready = True
        self.roam = False
        self.hole = None
        self.grab = None
        self.mouse = self.throw = (0, 0)
        self.last_motion = 0.
        self.reattaching = False
        self.rotating = None
        self.rot_base = self.hold_until = 0.
        self.grounded = self.hand_bounce_active = False
        self.characters.append(self.capture_character())
        self.active_character = len(self.characters)-1

    def delete_selected_gilla(self, event=None):
        if not self.characters:
            return
        index = self.active_character
        self.characters.pop(index)
        if not self.characters:

            self.active_character = -1
            self.grab = None
            self.cv.delete("all")
            self.parts_cv.delete("all")
            return
        self.active_character = min(index, len(self.characters)-1)
        self.load_character(self.active_character)
        self.grab = None

    def pick_character(self, x, y):
        if not self.characters:
            return
        self.save_character(self.active_character)
        for i in range(len(self.characters)-1, -1, -1):
            c = self.characters[i]
            if c["split_start"] is not None or c["join_start"] is not None:
                continue
            if not c["halves"]:
                self.load_character(i)
                for name, limb in self.limbs.items():
                    if limb.attached or name in self.exploded:
                        continue
                    if math.hypot(x-limb.x, y-limb.y) < (34 if name == "head" else 43):
                        self.active_character = i
                        return
        for i in range(len(self.characters)-1, -1, -1):
            c = self.characters[i]
            if c["split_start"] is not None or c["join_start"] is not None:
                continue
            self.load_character(i)
            objs = c["halves"] or [c["body"]]
            if any(math.hypot(x-o.x, y-o.y) < 75 for o in objs):
                self.active_character = i
                return
            if not c["halves"] and any(
                name not in self.exploded and
                math.hypot(x-self.limb_point(name)[0], y-self.limb_point(name)[1]) < 34
                for name in self.limbs):
                self.active_character = i
                return
        self.load_character(self.active_character)

    def collide_gillas(self):
        for i, first in enumerate(self.characters):
            for second in self.characters[i+1:]:
                aa = first["halves"] or [first["body"]]
                bb = second["halves"] or [second["body"]]
                for a in aa:
                    for b in bb:
                        dx, dy = b.x-a.x, b.y-a.y
                        distance = math.hypot(dx,dy)
                        minimum = 72 if first["halves"] or second["halves"] else BODY_R*2
                        if distance >= minimum:
                            continue
                        nx,ny = (dx/distance,dy/distance) if distance>.01 else (1.,0.)
                        overlap = (minimum-distance)*.5
                        a.x -= nx*overlap
                        a.y -= ny*overlap
                        b.x += nx*overlap
                        b.y += ny*overlap
                        relative = (b.vx-a.vx)*nx+(b.vy-a.vy)*ny
                        if relative < 0:
                            impulse = -.65*relative
                            a.vx -= nx*impulse
                            a.vy -= ny*impulse
                            b.vx += nx*impulse
                            b.vy += ny*impulse

    def bind_input(self, w):
        w.bind("<ButtonPress-1>", self.on_press)
        w.bind("<B1-Motion>", self.on_drag)
        w.bind("<ButtonRelease-1>", self.on_release)
        w.bind("<ButtonPress-3>", self.on_rot_press)
        w.bind("<B3-Motion>", self.on_rot_drag)
        w.bind("<ButtonRelease-3>", self.on_rot_release)


    def tf(self, lx, ly):
        b = self.body
        x, y = rot(lx, ly, b.ang)
        return b.x + x, b.y + y

    def head_angle(self):
        h = self.limbs["head"]
        return self.body.ang + h.rel if h.attached else h.ang

    def shoulder(self, name):
        sg = -1 if name == "L" else 1
        return self.tf(sg * 34, -18)

    def rest_of(self, name):
        if name == "head":
            return self.tf(0, -58)
        sg = -1 if name == "L" else 1
        return self.tf(sg * (34 + ARM_DX * ARM_LEN), -18 + ARM_DY * ARM_LEN)

    def center_rest(self, name):
        if name == "head":
            return self.rest_of(name)
        sx, sy = self.shoulder(name)
        hx, hy = self.rest_of(name)
        return (sx + hx) / 2, (sy + hy) / 2

    def rest_ang(self, name):
        if name == "head":
            return self.body.ang
        sg = -1 if name == "L" else 1
        return self.body.ang + math.atan2(ARM_DY, sg * ARM_DX)

    def socket(self, name):
        return self.tf(0, -40) if name == "head" else self.shoulder(name)

    def limb_point(self, name):
        l = self.limbs[name]
        if not l.attached:
            return l.x, l.y
        rx, ry = self.rest_of(name)
        return rx + l.s[0], ry + l.s[1]

    def hand_of_detached(self, name):
        l = self.limbs[name]
        if name == "head":
            return l.x, l.y
        dx, dy = rot(ARM_LEN / 2, 0, l.ang)
        return l.x + dx, l.y + dy

    def cord_width(self, name):
        l = self.limbs[name]
        if l.cord is None:
            return 0.0
        sx, sy = self.socket(name)
        hx, hy = self.hand_of_detached(name)
        ratio = clamp(math.hypot(hx - sx, hy - sy) / CORD_MAX, 0, 1)
        life = clamp(1 - l.cord["age"] / (CORD_LIFE * 60), 0, 1)
        return CORD_W0 * life * (1 - 0.6 * ratio)


    def on_g(self, e=None):
        if self.window_shattered:
            self.window_shattered = False
            self.window_hits = 0
            self.glass_shards.clear()
            self.glass_motion.clear()
            self.holes.clear()
            self.root.attributes("-alpha", 1.0)
            self.previous_window_position = None
            self.roam = False
            self.roam_win.withdraw()
            wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
            self.body.x = wx + self.cv.winfo_width()/2
            self.body.y = wy + self.cv.winfo_height()/2
            self.body.vx = self.body.vy = 0
    def on_r(self, e):

        if self.join_start is None and (self.halves is not None or self.split_start is not None):
            self.join_start = time.monotonic()
            if self.halves is not None:
                self.join_from = [(h.x, h.y, h.ang) for h in self.halves]
            else:
                b = self.body
                spread = 4 + 62 * self.split_amount
                self.join_from = [(b.x-spread, b.y, b.ang),
                                  (b.x+spread, b.y, b.ang)]
            self.split_start = None
            self.grab = None
        for name in self.exploded:
            self.regen_stage[name] = 0
        self.reattaching = self.join_start is None

    def on_press(self, e):
        self.pick_character(e.x_root, e.y_root)
        if self.split_start is not None or self.join_start is not None:
            self.grab = None
            return
        mx, my = e.x_root, e.y_root
        self.mouse = (mx, my)
        if self.halves is not None and self.join_start is None:
            for i, half in enumerate(self.halves):
                if math.hypot(mx-half.x, my-half.y) < 95:
                    self.grab = ["half", i, half.x-mx, half.y-my]
                    return
        for name, l in self.limbs.items():
            if name in self.exploded or self.halves is not None:
                continue
            px, py = self.limb_point(name)
            if math.hypot(mx - px, my - py) < 30:
                self.grab = ["limb" if l.attached else "free", name, (px if l.attached else l.x) - mx, (py if l.attached else l.y) - my]
                return
        if self.halves is not None:
            return
        b = self.body
        if math.hypot(mx - b.x, my - b.y) < 60:
            self.grab = ["body", "body", b.x - mx, b.y - my]

    def on_drag(self, e):
        if self.split_start is not None or self.join_start is not None:
            self.grab = None
            return
        mx, my = e.x_root, e.y_root
        px, py = self.mouse
        self.throw = (mx - px, my - py)
        self.mouse = (mx, my)
        self.last_motion = time.monotonic()
        if self.grab:
            kind, name, ox, oy = self.grab
            if kind == "half":
                half = self.halves[name]
                desired_x, desired_y = mx+ox, my+oy
                if not self.half_escaped[name] and not self.roam and not self.window_shattered:
                    left, top, right, bottom = self.window_bounds()

                    outside = (desired_x < left+35 or desired_x > right-35 or
                               desired_y < top+35 or desired_y > bottom-35)
                    if outside and math.hypot(*self.throw) >= self.half_break_speed:
                        self.half_escaped[name] = True
                        hx = clamp(desired_x,left,right)
                        hy = clamp(desired_y,top,bottom)
                        self.holes.append((hx-left,hy-top))
                        self.spawn_break_glass(hx,hy,1.1)
                    else:
                        desired_x = clamp(desired_x,left+35,right-35)
                        desired_y = clamp(desired_y,top+35,bottom-35)
                half.x, half.y = desired_x, desired_y
                if self.half_escaped[name] and not self.part_outside(half.x,half.y):
                    self.half_escaped[name] = False
            elif kind == "body":
                self.body.x, self.body.y = mx + ox, my + oy
                self.check_pull_break(self.body.x, self.body.y)
            elif kind == "free":
                l = self.limbs[name]
                l.x, l.y = mx + ox, my + oy
                self.check_limb_exit(l)

    def on_release(self, e):
        if self.split_start is not None or self.join_start is not None:
            self.grab = None
            return
        if not self.grab:
            return
        kind, name, _, _ = self.grab
        fresh = time.monotonic() - self.last_motion < 0.1
        v = self.throw if fresh else (0, 0)
        speed = math.hypot(*v)
        vel = (clamp(v[0] * FLING, -MAX_THROW, MAX_THROW),
               clamp(v[1] * FLING, -MAX_THROW, MAX_THROW))

        if kind == "half":
            half = self.halves[name]
            half.vx, half.vy = vel

            half.av += clamp(v[0]*.006, -.12, .12)
            self.grab = None
            return
        if kind == "body":
            b = self.body
            b.vx, b.vy = v
            b.av += v[0] * 0.02
            self.hold_until = 0.0
            self.grab = None
            if not self.window_shattered and not any(not l.attached and not
                       (self.cv.winfo_rootx() <= l.x <= self.cv.winfo_rootx()+self.cv.winfo_width()
                        and self.cv.winfo_rooty() <= l.y <= self.cv.winfo_rooty()+self.cv.winfo_height())
                       for l in self.limbs.values()) and not self.halves:
                self.try_reenter()
            return
        elif kind == "free":
            l = self.limbs[name]
            l.vx, l.vy = vel

        elif kind == "limb" and fresh and speed > FLING_MIN:
            self.detach(name, vel=vel)
        self.grab = None

    def try_reenter(self):

        if not self.roam or self.window_shattered:
            return
        wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
        ww, wh = self.cv.winfo_width(), self.cv.winfo_height()
        b = self.body
        if wx <= b.x <= wx + ww and wy <= b.y <= wy + wh:
            self.roam = False
            self.hole = None

            self.grounded = False

    def on_wheel(self, e):
        self.scroll(1 if e.delta > 0 else -1)

    def scroll(self, d):
        b = self.body
        b.ang += d * SCROLL_STEP
        b.av = 0.0
        self.hold_until = time.monotonic() + HOLD_SECS

    def on_rot_press(self, e):

        self.rotating = None
        if not self.grab or self.grab[0] != "free":
            return
        name = self.grab[1]
        limb = self.limbs.get(name)
        if limb is not None and not limb.attached and name not in self.exploded:
            self.explode_limb(name)
            self.grab = None

    def on_rot_drag(self, e):
        pass  

    def on_rot_release(self, e):
        self.rotating = None

    def on_jump(self, event=None):

        if self.split_start is not None or self.join_start is not None:
            return
        if self.halves is not None:
            for half in self.halves:
                floor = self.work[3] if self.roam else self.cv.winfo_rooty()+self.cv.winfo_height()
                if half.y+35 >= floor-5 and half.vy >= -1:
                    half.vy = -11.5
            return
        if self.grab or not self.jump_ready or not self.grounded:
            return
        self.body.vy = -12.5
        if self.roam and not self.window_shattered:
            wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
            ww = self.cv.winfo_width()
            if self.body.x < wx:
                self.body.vx = max(self.body.vx, 8)
            elif self.body.x > wx + ww:
                self.body.vx = min(self.body.vx, -8)
        self.grounded = False
        self.jump_ready = False


    def on_e(self, event=None):

        if (self.split_start is None and self.join_start is None
                and self.halves is None and not self.reattaching
                and not self.exploded
                and all(l.attached for l in self.limbs.values())):
            self.split_start = time.monotonic()
            self.grab = None
            self.rotating = None
            self.split_done = False
            self.split_amount = 0.0
            self.reattaching = False

    def explode_limb(self, name):
        if name in self.exploded:
            return
        l = self.limbs[name]
        self.exploded.add(name)
        l.attached = False
        l.cord = None
        l.vx = l.vy = l.av = 0.0

        if self.grab and self.grab[1] == name:
            self.grab = None
        self.spawn_blood(l.x, l.y, 75)
        if not hasattr(self, "crush_debris"):
            self.crush_debris = []
        for _ in range(24):
            a = random.uniform(0, math.tau)
            speed = random.uniform(2, 12)
            self.crush_debris.append([l.x, l.y, math.cos(a)*speed,
                                      math.sin(a)*speed-3, 42,
                                      random.uniform(2, 7), self.fur_color])
        self.crush_debris = self.crush_debris[-240:]

    def window_bounds(self):
        wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
        return wx, wy, wx+self.cv.winfo_width(), wy+self.cv.winfo_height()

    def part_outside(self, x, y):
        left, top, right, bottom = self.window_bounds()
        return not (left <= x <= right and top <= y <= bottom)

    def activate_desktop(self, x, y):

        if not self.roam and self.part_outside(x, y):
            left, top, right, bottom = self.window_bounds()
            self.start_roam(("part", 20, clamp(x,left,right),
                             clamp(y,top,bottom)), left, top)

    def collide_detached_stable(self, limb):
        radius = HEAD_R if limb.name == "head" else HAND_R
        if self.window_shattered or self.part_outside(limb.x, limb.y):
            left, top, right, bottom = self.work
        else:
            wl, wt, wr, wb = self.window_bounds()
            sl, st, sr, sb = self.work
            left, top = max(wl, sl), max(wt, st)
            right, bottom = min(wr, sr), min(wb, sb)
        if limb.x < left + radius:
            limb.x = left + radius
            limb.vx = max(0., limb.vx) * .25
        elif limb.x > right - radius:
            limb.x = right - radius
            limb.vx = min(0., limb.vx) * .25
        if limb.y < top + radius:
            limb.y = top + radius
            limb.vy = max(0., limb.vy) * .25
        elif limb.y >= bottom - radius:
            limb.y = bottom - radius

            limb.vy = 0.
            limb.vx *= .78
            limb.av *= .82
            if abs(limb.vx) < .08:
                limb.vx = 0.
            if abs(limb.av) < .002:
                limb.av = 0.

    def check_limb_exit(self, l):
        if l.attached:
            return
        left, top, right, bottom = self.window_bounds()
        radius = HEAD_R if l.name == "head" else HAND_R
        outside = self.part_outside(l.x, l.y)
        if not outside:
            l.outside = False
            l.breached = False
            return
        if self.window_shattered or self.roam or getattr(l, "breached", False):
            l.outside = True
            l.breached = True
        else:
            held = (self.grab is not None and self.grab[0] == "free"
                    and self.limbs.get(self.grab[1]) is l)
            pull_speed = math.hypot(*self.throw) if held else 0.0
            impact_speed = math.hypot(l.vx, l.vy) if not held else 0.0

            if max(pull_speed, impact_speed) >= 38.0:
                l.breached = True
                l.outside = True
                edge_x = clamp(l.x, left, right)
                edge_y = clamp(l.y, top, bottom)
                self.holes.append((edge_x-left, edge_y-top))
                self.spawn_break_glass(edge_x, edge_y, .55)
            else:
                l.x = clamp(l.x, left+radius, right-radius)
                l.y = clamp(l.y, top+radius, bottom-radius)
                if not held:
                    l.vx *= -.25
                    l.vy *= -.25
                l.outside = False
        if l.outside and not self.parts_win.winfo_viewable():
            self.parts_win.deiconify()
            self.parts_win.lift()

    def check_pull_break(self, x, y):
        if self.roam or math.hypot(*self.throw) < 32:
            return
        wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
        ww, wh = self.cv.winfo_width(), self.cv.winfo_height()
        if x < wx-45 or x > wx+ww+45 or y < wy-45 or y > wy+wh+45:
            hx, hy = clamp(x, wx, wx+ww), clamp(y, wy, wy+wh)
            self.start_roam(("pull", math.hypot(*self.throw), hx, hy), wx, wy)

    def update_special(self):
        now = time.monotonic()
        if now < self.walk_until and not self.grab and self.split_start is None:
            self.walk_phase += .22
            b = self.body
            b.vx = clamp(b.vx + self.walk_direction * .75, -6, 6)

            for i, name in enumerate(("L", "R")):
                l = self.limbs[name]
                if l.attached:
                    l.s[0] += math.sin(self.walk_phase + i * math.pi) * 3
                    l.s[1] += math.cos(self.walk_phase + i * math.pi) * 2
        if self.join_start is not None:
            t = min(1.0, (now-self.join_start)/self.join_duration)

            u = t*t*(3-2*t)
            left, right = self.join_from
            cx = (left[0]+right[0])/2
            cy = (left[1]+right[1])/2
            self.body.x, self.body.y = cx, cy
            self.body.ang = left[2]*(1-u)
            self.split_amount = 1-u
            if t >= 1.0:
                self.join_start = None
                self.join_from = None
                self.halves = None
                self.half_escaped = [False,False]
                self.reattaching = True
                self.split_amount = 0.0
                self.split_done = False
                self.body.vx = self.body.vy = self.body.av = 0.0
        if self.split_start is not None:
            self.split_amount = min(1.0, (now - self.split_start) / self.split_duration)
            if random.random() < .65:

                distance = 4 + 62*self.split_amount
                for side in (-1, 1):
                    edge_x = self.body.x + side*distance
                    edge_y = self.body.y + random.uniform(-37, 37)
                    self.spawn_blood(edge_x, edge_y, 2,
                                     math.pi if side < 0 else 0)
            if self.split_amount >= 1:
                self.split_start = None
                self.split_done = True
                b = self.body
                self.halves = [Obj(b.x - 65, b.y), Obj(b.x + 65, b.y)]
                self.half_escaped = [False, False]
                for side, half in zip((-1, 1), self.halves):
                    half.vx = side * 3.5 + b.vx
                    half.vy = -2 + b.vy
                    half.ang = b.ang
                    half.av = side * .025
        if self.halves is not None and self.join_start is None:
            for i, half in enumerate(self.halves):
                if self.grab and self.grab[0] == "half" and self.grab[1] == i:
                    continue
                half.vy += GRAV
                half.x += half.vx
                half.y += half.vy
                half.ang += half.av
                half.av *= .985
                half.vx *= .995

                if self.roam or self.window_shattered or self.half_escaped[i]:
                    boundary = self.work
                else:
                    boundary = self.window_bounds()

                    x,y = half.x,half.y
                    if (x < boundary[0]+35 or x > boundary[2]-35 or
                        y < boundary[1]+35 or y > boundary[3]-35):
                        if math.hypot(half.vx,half.vy) >= self.half_break_speed:
                            self.half_escaped[i] = True
                            hx = clamp(x,boundary[0],boundary[2])
                            hy = clamp(y,boundary[1],boundary[3])
                            self.holes.append((hx-boundary[0],hy-boundary[1]))
                            self.spawn_break_glass(hx,hy,1.1)
                            boundary = self.work
                self.collide(half,boundary,(0,0),35)
                if self.half_escaped[i] and not self.part_outside(half.x,half.y):
                    self.half_escaped[i] = False
        for name in list(self.regen_stage):
            self.regen_stage[name] += 1
            if self.regen_stage[name] >= 90:
                self.exploded.discard(name)
                self.regen_stage.pop(name)
                self.limbs[name].attached = True
                self.limbs[name].cord = None


    def detach(self, name, vel=None):
        if (self.split_start is not None or self.join_start is not None
                or self.halves is not None):
            return
        l = self.limbs[name]
        px, py = self.limb_point(name)
        if name == "head":
            cx, cy, ang = px, py, self.head_angle()
        else:
            sx, sy = self.shoulder(name)
            cx, cy, ang = (sx + px) / 2, (sy + py) / 2, self.rest_ang(name)
        l.x, l.y, l.ang = cx, cy, ang
        l.av = random.uniform(-0.15, 0.15)
        if vel is None:
            l.vx = self.body.vx + l.s[0] * 0.25
            l.vy = self.body.vy + l.s[1] * 0.25
        else:
            l.vx, l.vy = vel
            l.av = clamp(vel[0] * 0.01, -0.4, 0.4)
        l.attached = False
        l.breached = self.roam or self.window_shattered or self.part_outside(cx, cy)
        l.outside = self.part_outside(cx, cy)
        l.s = [0.0, 0.0]
        l.rel = 0.0
        l.cord = {"age": 0}
        sx, sy = self.socket(name)
        self.spawn_blood(sx, sy, 40)
        if vel is None:
            mx, my = self.mouse
            self.grab = ["free", name, l.x - mx, l.y - my]

    def spawn_blood(self, x, y, n, direction=None):
        direction = direction if direction is not None else random.uniform(-math.pi, 0)
        for _ in range(min(n, 140)):
            a = direction + random.gauss(0, .8)
            speed = random.uniform(2, 12) * (1.4 if n >= 30 else 1)
            vx, vy = math.cos(a)*speed, math.sin(a)*speed - 2
            life = random.randint(35, 105)
            radius = random.choice((1.5, 2, 2.5, 3, 4, 5))
            self.blood_trails.append([x, y, vx, vy, life, radius, x, y])
        self.blood_trails = self.blood_trails[-1000:]

    def spawn_break_glass(self, x, y, intensity=1):
        for i in range(min(75, int(24*intensity))):
            angle = random.uniform(0, math.tau)
            speed = random.uniform(2, 12)*min(2.5, intensity)
            self.glass_motion.append([x, y, math.cos(angle)*speed,
                                      math.sin(angle)*speed-2,
                                      random.randint(24, 85),
                                      random.uniform(3, 12), angle,
                                      random.uniform(-.25, .25)])
        self.glass_motion = self.glass_motion[-400:]

    def start_roam(self, hit, wx, wy):
        _, impact, hx, hy = hit
        self.roam = True
        self.hole = (hx - wx, hy - wy)
        self.holes.append(self.hole)
        self.spawn_break_glass(hx, hy, max(1, min(2.4, impact/15)))
        self.roam_win.deiconify()
        self.roam_win.lift()
        self.spawn_blood(hx, hy, 30)

    def collide(self, o, rect, wv, r, allow_break=False):
        L, T, R, B = rect
        wvx, wvy = wv
        if o.x - r < L:
            rel = o.vx - wvx
            if rel < 0:
                if allow_break and -rel > BREAK_SPEED:
                    return ("break", -rel, o.x, o.y)
                o.vx = wvx - rel * REST
                o.av += -rel * 0.012 + o.vy * 0.01
            o.x = L + r
        if o.x + r > R:
            rel = o.vx - wvx
            if rel > 0:
                if allow_break and rel > BREAK_SPEED:
                    return ("break", rel, o.x, o.y)
                o.vx = wvx - rel * REST
                o.av += -rel * 0.012 - o.vy * 0.01
            o.x = R - r
        if o.y - r < T:
            rel = o.vy - wvy
            if rel < 0:
                o.vy = wvy - rel * REST
                o.av += o.vx * 0.01
            o.y = T + r
        if o.y + r > B:
            rel = o.vy - wvy
            if rel > 0:
                if rel > 1.0:
                    o.vy = wvy - rel * REST
                    if rel > BOUNCE_MIN:
                        o.av += -rel * 0.006 * random.choice((-1, 1))
                else:
                    o.vy = wvy
            o.vx *= FRICTION
            o.y = B - r
        return None

    def limb_contacts(self, rect):
        L, T, R, B = rect
        b = self.body
        for name, l in self.limbs.items():
            if not l.attached:
                continue
            r = HEAD_R if name == "head" else HAND_R
            hx, hy = self.limb_point(name)

            best = None
            for nx, ny, pen in (
                (0.0, -1.0, (hy + r) - B),
                (0.0, 1.0, T - (hy - r)),
                (1.0, 0.0, L - (hx - r)),
                (-1.0, 0.0, (hx + r) - R),
            ):
                if pen > 0 and (best is None or pen > best[2]):
                    best = (nx, ny, pen)
            if best is None:
                continue

            nx, ny, pen = best

            rx, ry = hx - b.x, hy - b.y


            b.x += nx * pen
            b.y += ny * pen


            vpx = b.vx - b.av * ry
            vpy = b.vy + b.av * rx
            vn = vpx * nx + vpy * ny


            if vn < 0:
                b.vx -= vn * nx * HAND_STOP
                b.vy -= vn * ny * HAND_STOP

            if ny == -1.0 and name in ("L", "R"):
                b.av *= .98

            if ny == -1.0:
                b.vx *= FRICTION


    def check_window_smash(self, wx, wy, ww, wh):
        now = time.monotonic()
        prev = self.previous_window_position
        self.previous_window_position = (wx, wy)
        if self.window_shattered or prev is None or now < self.impact_cooldown:
            return
        dx, dy = wx-prev[0], wy-prev[1]
        screen_w, screen_h = self.sw, self.sh

        impacts = ((wx <= 2 and dx < -9, 0, wh/2),
                   (wx+ww >= screen_w-2 and dx > 9, ww, wh/2),
                   (wy <= 2 and dy < -9, ww/2, 0),
                   (wy+wh >= screen_h-2 and dy > 9, ww/2, wh))
        for hit, hx, hy in impacts:
            if not hit:
                continue
            self.impact_cooldown = now + .38
            self.window_hits += 1
            self.spawn_glass(hx, hy, 16 + self.window_hits*4)
            self.spawn_break_glass(wx+hx, wy+hy, 1.2)
            if self.window_hits >= 7:
                self.shatter_window()
            break

    def spawn_glass(self, x, y, count):
        for _ in range(count):
            self.glass_shards.append((x+random.uniform(-50,50),
                                      y+random.uniform(-50,50),
                                      random.uniform(3,13),
                                      random.uniform(0, math.tau)))
        self.glass_shards = self.glass_shards[-220:]

    def shatter_window(self):
        self.window_shattered = True
        self.roam = True
        self.hole = (self.cv.winfo_width()/2, self.cv.winfo_height()/2)
        self.roam_win.deiconify()
        self.roam_win.lift()

        self.root.attributes("-alpha", 0.01)
        self.roam_win.attributes("-topmost", True)
        self.roam_win.lift()
        self.roam_win.focus_force()
        self.body.vx += random.choice((-3.5, 3.5))
        self.body.vy = max(3.0, self.body.vy)
        self.grounded = False
        self.jump_ready = False

        self.spawn_break_glass(self.cv.winfo_rootx()+self.cv.winfo_width()/2,
                               self.cv.winfo_rooty()+self.cv.winfo_height()/2, 2.5)
        self.spawn_glass(self.cv.winfo_width()/2,
                         self.cv.winfo_height()/2, 100)

    def check_jump_reentry(self):
        if not self.roam or self.window_shattered or self.halves is not None:
            return
        wx, wy = self.cv.winfo_rootx(), self.cv.winfo_rooty()
        ww, wh = self.cv.winfo_width(), self.cv.winfo_height()
        b = self.body
        if (wx+BODY_R < b.x < wx+ww-BODY_R and
                wy+BODY_R < b.y < wy+wh-BODY_R):
            self.roam = False
            self.grounded = False
            self.jump_ready = False

    def step(self):
        cv = self.cv
        wx, wy = cv.winfo_rootx(), cv.winfo_rooty()
        ww, wh = cv.winfo_width(), cv.winfo_height()
        if not self._multi_sim:
            self.check_window_smash(wx, wy, ww, wh)
        wvx, wvy = wx - self.pwx, wy - self.pwy
        self.pwx, self.pwy = wx, wy

        roam = self.roam
        rect = self.work if roam else (wx, wy, wx + ww, wy + wh)
        wv = (0.0, 0.0) if roam else (wvx, wvy)
        b = self.body
        held_body = bool((self.grab and self.grab[0] == "body") or self.join_start is not None)

        self.update_special()

        if not held_body:
            b.vy += GRAV
            if self.rotating == "body":
                pass
            elif time.monotonic() < self.hold_until:
                b.av *= 0.9
            else:
                angle = wrap(b.ang)
                floor = self.grounded
                if self.righting_cooldown:
                    self.righting_cooldown -= 1
                if floor and abs(angle) > 0.35:
                    self.righting_stable = 0
                    if abs(angle) > 0.65:
                        self.righting_bounced = False
                    err = -angle
                    if abs(abs(angle) - math.pi) < 0.1:
                        err = math.copysign(math.pi, b.av if abs(b.av) > .01 else -angle)
                    b.av = clamp(b.av + clamp(.035 * err - .26 * b.av, -.018, .018), -.16, .16)
                    b.vx += b.av * 1.2
                elif floor:
                    b.av += clamp(-.028 * angle - .32 * b.av, -.018, .018)
                    stable = abs(angle) < .2 and abs(b.av) < .03 and abs(b.vx) < 3
                    self.righting_stable = self.righting_stable + 1 if stable else 0
                    if self.righting_stable > 9:
                        b.av *= .4
                        if not self.righting_bounced and not self.righting_cooldown:
                            b.vy = -5
                            self.righting_bounced = True
                            self.righting_cooldown = 90
                else:
                    b.av += clamp(-.002 * angle - .014 * b.av, -.006, .006)
                b.av *= .985
            b.ang += b.av
            b.x += b.vx
            b.y += b.vy
            b.vx *= 0.995
        hit = self.collide(b, rect, wv, BODY_R, allow_break=(not roam and not held_body))
        if hit:
            self.start_roam(hit, wx, wy)

        self.check_jump_reentry()
        self.grounded = abs((b.y + BODY_R) - rect[3]) < 2
        if self.grounded and b.vy >= -0.5:
            self.jump_ready = True


        self.limb_contacts(rect)


        for name, l in self.limbs.items():
            if name in self.exploded:
                continue
            if self.split_start is not None or self.join_start is not None or self.halves is not None:
                if l.attached:
                    l.s = [0.0, 0.0]
                    l.rel = 0.0
                    l.cord = None
                    continue
            if l.attached:
                if self.grab and self.grab[0] == "limb" and self.grab[1] == name:
                    rx, ry = self.rest_of(name)
                    mx, my = self.mouse
                    l.s = [mx - rx, my - ry]
                    if math.hypot(*l.s) > DETACH_DIST:
                        self.detach(name)
                else:
                    l.s[0] *= SPRING
                    l.s[1] *= SPRING
                    if name == "head" and self.rotating != "head":
                        l.rel = l.rel * HEAD_SPRING - b.av * HEAD_LAG
                continue

            if l.cord is not None and not self.reattaching:
                l.cord["age"] += 1
                sx, sy = self.socket(name)
                hx, hy = self.hand_of_detached(name)
                dist = math.hypot(hx - sx, hy - sy)
                if dist > CORD_MAX or self.cord_width(name) < 1.0:
                    self.spawn_blood(sx, sy, 25)
                    self.spawn_blood((sx + hx) / 2, (sy + hy) / 2, 10)
                    l.cord = None
                elif random.random() < 0.05:
                    mx, my = (sx + hx) / 2, (sy + hy) / 2
                    self.spawn_blood(mx, my, 1)

            if random.random() < 0.3:
                sx, sy = self.socket(name)
                self.spawn_blood(sx, sy, 1)
            if self.grab and self.grab[0] == "free" and self.grab[1] == name:
                continue
            if self.reattaching:
                tx, ty = self.center_rest(name)
                ta = self.rest_ang(name)
                l.x += (tx - l.x) * REATTACH_K
                l.y += (ty - l.y) * REATTACH_K
                l.ang += wrap(ta - l.ang) * REATTACH_K
                l.vx = l.vy = 0.0
                if math.hypot(tx - l.x, ty - l.y) < REATTACH_R:
                    l.attached = True
                    l.s = [0.0, 0.0]
                    l.rel = 0.0
                    l.cord = None
                continue

            l.vy += GRAV
            l.x += l.vx
            l.y += l.vy
            l.av *= 0.97
            l.ang += l.av
            l.av *= .993
            self.check_limb_exit(l)

            self.collide_detached_stable(l)

        if self.reattaching and not self.regen_stage and all(l.attached for l in self.limbs.values()):
            self.reattaching = False

        if self._multi_sim:
            return

        bottom = rect[3]
        for p in self.parts:
            p[2] *= 0.98
            p[3] += 0.35
            p[0] += p[2]
            p[1] += p[3]
            if p[1] > bottom:
                p[1], p[2], p[3] = bottom, p[2] * 0.5, 0.0
            p[4] -= 1
        self.parts = [p for p in self.parts if p[4] > 0]
        for p in self.blood_trails:
            p[6], p[7] = p[0], p[1]
            p[0] += p[2]
            p[1] += p[3]
            p[2] *= .987
            p[3] += .32
            if p[1] > bottom:
                p[1] = bottom
                p[2] *= .7
                p[3] *= -.12
                p[4] -= 4
            p[4] -= 1
        self.blood_trails = [p for p in self.blood_trails if p[4] > 0]
        for g in self.glass_motion:
            g[0] += g[2]
            g[1] += g[3]
            g[3] += .19
            g[2] *= .99
            g[6] += g[7]
            g[4] -= 1
        self.glass_motion = [g for g in self.glass_motion if g[4] > 0]


    def draw_cord(self, c, ox, oy, sx, sy, ex, ey, w, seed):
        dist = math.hypot(ex - sx, ey - sy)
        if dist < 4 or w < 0.8:
            return
        t_now = time.monotonic()
        sag = dist * 0.09 * (1 + 0.05 * math.sin(t_now * 6 + seed))
        pts = []
        n = 10
        for i in range(n + 1):
            t = i / n
            x = sx + (ex - sx) * t
            y = sy + (ey - sy) * t + sag * 4 * t * (1 - t)
            x += math.sin(t * math.pi * 3 + t_now * 5 + seed) * w * 0.25
            pts.append((x, y))

        def flat(offy=0.0):
            out = []
            for x, y in pts:
                out += [x + ox, y + oy + offy]
            return out

        c.create_line(*flat(), fill=FLESH_D, width=w + 2, smooth=True, capstyle=tk.ROUND)
        c.create_line(*flat(), fill=FLESH, width=w, smooth=True, capstyle=tk.ROUND)
        if w > 3:
            c.create_line(*flat(-w * 0.25), fill=FLESH_HI,
                          width=max(1, w * 0.22), smooth=True, capstyle=tk.ROUND)

    def draw_figure(self, c, ox, oy):
        b = self.body

        def oval(x, y, rx, ry, fill, outline=""):
            c.create_oval(x + ox - rx, y + oy - ry, x + ox + rx, y + oy + ry,
                          fill=fill, outline=outline)

        def blob(x, y, rx, ry, a, fill, outline=""):
            c.create_polygon(ellipse(x + ox, y + oy, rx, ry, a),
                             fill=fill, outline=outline, width=2)

        def head(x, y, a):
            blob(x, y, 28, 27, a, self.fur_color, self.fur_shadow)
            for sg in (-1, 1):
                ex, ey = rot(sg * 27, -4, a)
                blob(x + ex, y + ey, 9, 9, a, GREY, GREY_L)
            fx, fy = rot(0, 6, a)
            blob(x + fx, y + fy, 19, 17, a, GREY)
            for sg in (-1, 1):
                ex, ey = rot(sg * 9, -7, a)
                blob(x + ex, y + ey, 8, 8, a, WHITE, "#555")
                px, py = rot(sg * 9.5, -6, a)
                blob(x + px, y + py, 4, 4, a, PUPIL)
            for sg in (-1, 1):
                nx, ny = rot(sg * 3, 9, a)
                blob(x + nx, y + ny, 1.6, 1.6, a, "#333")
            mx, my = rot(0, 15, a)
            blob(x + mx, y + my, 7, 2.5, a, MOUTH)

        def arm(ax, ay, hx, hy):
            c.create_line(ax + ox, ay + oy, hx + ox, hy + oy,
                          width=26, fill=self.fur_shadow, capstyle=tk.ROUND)
            c.create_line(ax + ox, ay + oy, hx + ox, hy + oy,
                          width=21, fill=self.fur_color, capstyle=tk.ROUND)
            d = math.hypot(hx - ax, hy - ay) or 1
            ux, uy = (hx - ax) / d, (hy - ay) / d
            px, py = -uy, ux
            oval(hx, hy, 12, 12, self.fur_color, self.fur_shadow)
            for s in (-5, 5):
                oval(hx + ux * 10 + px * s, hy + uy * 10 + py * s, 4, 4, GREY_L)

        blob(b.x, b.y, 40, 46, b.ang, self.fur_color, self.fur_shadow)
        bx, by = rot(0, 12, b.ang)
        blob(b.x + bx, b.y + by, 22, 26, b.ang, GREY)

        for name, l in self.limbs.items():
            if name in self.exploded:
                continue
            sx, sy = self.socket(name)
            seed = (ord(name[0]) % 7) * 0.9
            if l.attached:
                stretch = math.hypot(*l.s)
                if stretch > 6:
                    ex, ey = self.limb_point(name)
                    w = 3 + 7 * min(1.0, stretch / DETACH_DIST)
                    self.draw_cord(c, ox, oy, sx, sy, ex, ey, w, seed)
            elif l.cord is not None:
                ex, ey = self.hand_of_detached(name)
                w = self.cord_width(name)
                self.draw_cord(c, ox, oy, sx, sy, ex, ey, w, seed)

        for name, l in self.limbs.items():
            if name in self.exploded:
                continue
            if l.attached:
                if name == "head":
                    x, y = self.limb_point(name)
                    head(x, y, self.head_angle())
                else:
                    ax, ay = self.shoulder(name)
                    hx, hy = self.limb_point(name)
                    arm(ax, ay, hx, hy)
            else:
                sx, sy = self.socket(name)
                oval(sx, sy, 8, 8, BLOOD_STUMP)
                if name == "head":
                    head(l.x, l.y, l.ang)
                else:
                    dx, dy = rot(ARM_LEN / 2, 0, l.ang)
                    arm(l.x - dx, l.y - dy, l.x + dx, l.y + dy)

    def draw_split(self, c, ox, oy, only=None, strands=True):
        b = self.body
        progress = self.split_amount
        if self.join_start is not None:
            t = min(1.0, (time.monotonic()-self.join_start)/self.join_duration)
            u = t*t*(3-2*t)
            positions = []
            for i, (sx, sy, sa) in enumerate(self.join_from):
                center_x = (self.join_from[0][0]+self.join_from[1][0])/2
                center_y = (self.join_from[0][1]+self.join_from[1][1])/2
                target_x = center_x + (-4 if i == 0 else 4)
                positions.append((sx+(target_x-sx)*u,
                                  sy+(center_y-sy)*u, sa*(1-u)))
        elif self.halves is None:
            spread = 4 + 62 * progress
            positions = [(b.x - spread, b.y, b.ang),
                         (b.x + spread, b.y, b.ang)]
        else:
            positions = [(h.x, h.y, h.ang) for h in self.halves]
        for i, (x, y, angle) in enumerate(positions):
            if only is not None and i != only:
                continue
            side = -1 if i == 0 else 1

            def transform(px, py):
                dx, dy = rot(px, py, angle)
                return (x + dx + ox, y + dy + oy)
            outer = [*transform(0, -46)]
            for j in range(1, 25):
                t = -math.pi/2 + math.pi*j/24
                outer.extend(transform(side*40*math.cos(t), 46*math.sin(t)))
            outer.extend(transform(0, -46))
            c.create_polygon(*outer, fill=self.fur_color, outline=self.fur_shadow, width=3)
            cut_top = transform(0, -44)
            cut_bottom = transform(0, 44)
            c.create_line(*cut_top, *cut_bottom, fill="#a72b3c", width=7)

            ax, ay = transform(side*26, -22)
            hx, hy = transform(side*72, 18)
            c.create_line(ax, ay, hx, hy, fill=self.fur_shadow, width=25,
                          capstyle=tk.ROUND)
            c.create_line(ax, ay, hx, hy, fill=self.fur_color, width=19,
                          capstyle=tk.ROUND)
            c.create_oval(hx-13, hy-13, hx+13, hy+13,
                          fill=self.fur_color, outline=self.fur_shadow)

            def head_pt(px, py):
                return transform(px, py - 65)
            points = [*head_pt(0, -27)]
            for j in range(1, 25):
                t = -math.pi/2 + math.pi*j/24
                points.extend(head_pt(side*28*math.cos(t), 27*math.sin(t)))
            points.extend(head_pt(0, -27))
            c.create_polygon(*points, fill=self.fur_color,
                             outline=self.fur_shadow, width=2)
            c.create_line(*head_pt(0, -26), *head_pt(0, 26),
                          fill="#a72b3c", width=4)

            ex, ey = head_pt(side*12, -5)
            c.create_oval(ex-9, ey-9, ex+9, ey+9,
                          fill="white", outline="#444")
            c.create_oval(ex-4, ey-4, ex+4, ey+4, fill="#151515")
            earx, eary = head_pt(side*27, -2)
            c.create_oval(earx-8, eary-8, earx+8, eary+8,
                          fill="#999999", outline="#777777")

            if self.split_start is not None and self.join_start is None:
                gx, gy = transform(side*45, 2)
                c.create_oval(gx-18, gy-20, gx+18, gy+20, fill="#101010")
        if strands and (self.split_start is not None or self.join_start is not None):

            phase = time.monotonic() * 5
            for j in range(11):
                local_y = -37 + j * 7.4
                anchors = []
                for x, y, angle in positions:
                    dx, dy = rot(0, local_y, angle)
                    anchors.append((x + dx + ox, y + dy + oy))
                (lx, ly), (rx, ry) = anchors
                separation = math.hypot(rx-lx, ry-ly)
                if separation < 3:
                    continue
                wave = math.sin(phase+j*1.7) * min(7, separation*.06)
                mx, my = (lx+rx)/2, (ly+ry)/2 + wave
                width = max(1, round(4 * (1 - .65*self.split_amount)))
                c.create_line(lx, ly, mx, my, rx, ry,
                              fill="#a91e35", width=width, smooth=True)
                if j % 3 == 0:
                    c.create_line(lx, ly+2, mx, my+3, rx, ry+2,
                                  fill="#df5260", width=1, smooth=True)

    def draw_detached(self, c, name, ox, oy):
        l = self.limbs[name]
        if name in self.exploded:
            return
        x, y, a = l.x+ox, l.y+oy, l.ang
        if name == "head":
            c.create_polygon(ellipse(x,y,28,27,a), fill=self.fur_color,
                             outline=self.fur_shadow, width=2)
            for sg in (-1,1):
                dx,dy=rot(sg*27,-4,a)
                c.create_oval(x+dx-9,y+dy-9,x+dx+9,y+dy+9,
                              fill=GREY,outline=GREY_L)
            dx,dy=rot(0,6,a)
            c.create_polygon(ellipse(x+dx,y+dy,19,17,a),fill=GREY)
            for sg in (-1,1):
                dx,dy=rot(sg*9,-7,a)
                c.create_oval(x+dx-8,y+dy-8,x+dx+8,y+dy+8,
                              fill=WHITE,outline="#555")
                c.create_oval(x+dx-4,y+dy-4,x+dx+4,y+dy+4,fill=PUPIL)
        else:
            dx,dy=rot(ARM_LEN/2,0,a)
            c.create_line(x-dx,y-dy,x+dx,y+dy,fill=self.fur_shadow,
                          width=26,capstyle=tk.ROUND)
            c.create_line(x-dx,y-dy,x+dx,y+dy,fill=self.fur_color,
                          width=21,capstyle=tk.ROUND)
            c.create_oval(x+dx-12,y+dy-12,x+dx+12,y+dy+12,
                          fill=self.fur_color,outline=self.fur_shadow)

    def draw(self):
        if self.window_shattered:
            self.root.attributes("-alpha", 0.01)
            if not self.roam_win.winfo_viewable():
                self.roam_win.deiconify()
            self.roam_win.lift()
            self.roam_win.attributes("-topmost", True)
        if not self._multi_render:
            self.cv.delete("all")
            self.roam_cv.delete("all")
        if self.roam:
            hx, hy = self.hole
            self.cv.create_oval(hx - 35, hy - 35, hx + 35, hy + 35,
                                fill="#15100e", outline="#5a2a2a", width=3)
            target, ox, oy = self.roam_cv, 0, 0
        else:
            target = self.cv
            ox, oy = -self.cv.winfo_rootx(), -self.cv.winfo_rooty()
        if not self._multi_render:
            self.parts_cv.delete("all")
        any_outside = False
        if self.split_amount == 0 and self.halves is None:
            self.draw_figure(target, ox, oy)
        elif self.halves is not None and self.join_start is None and not self.roam and not self.window_shattered:

            for i, half in enumerate(self.halves):
                if self.part_outside(half.x, half.y):
                    any_outside = True
                    self.draw_split(self.parts_cv, 0, 0, only=i, strands=False)
                else:
                    self.draw_split(self.cv, ox, oy, only=i, strands=False)
        else:
            self.draw_split(target, ox, oy)
        for name, l in self.limbs.items():
            if l.attached or name in self.exploded:
                continue

            outside = self.part_outside(l.x,l.y) and not self.window_shattered
            if outside and not self.roam:
                any_outside = True
                self.draw_detached(self.parts_cv,name,0,0)
            else:
                self.draw_detached(target,name,ox,oy)
        if any_outside:
            self._any_outside_this_frame = True
        if self._multi_render:
            return
        if any_outside:
            if not self.parts_win.winfo_viewable():
                self.parts_win.deiconify()
            self.parts_win.lift()
        elif self.parts_win.winfo_viewable() and not self._multi_render:
            pass  
        if not self.window_shattered:
            width, height = self.cv.winfo_width(), self.cv.winfo_height()
            for hit in range(self.window_hits):
                rng = random.Random(hit + 91)
                cx = width*(.2+.6*rng.random())
                cy = height*(.2+.6*rng.random())
                for spoke in range(9):
                    a = spoke*math.tau/9+rng.uniform(-.15,.15)
                    distance = 35+hit*12+rng.uniform(0,40)
                    x2 = cx+math.cos(a)*distance
                    y2 = cy+math.sin(a)*distance
                    self.cv.create_line(cx,cy,x2,y2,fill="#7c9da9",width=2)
                    self.cv.create_line(x2,y2,x2+math.cos(a+.6)*18,
                                        y2+math.sin(a+.6)*18,fill="#a4bec8")
            for gx, gy, size, angle in self.glass_shards:
                points=[]
                for k in range(3):
                    a=angle+k*math.tau/3
                    points.extend((gx+size*math.cos(a),gy+size*math.sin(a)))
                self.cv.create_polygon(*points,fill="#c6e8f3",outline="#6e9db4")
        for j, (hx, hy) in enumerate(self.holes[-20:]):
            rng = random.Random(j*317 + int(hx)*17 + int(hy))
            outline = []
            for k in range(15):
                angle = k*math.tau/15
                r = rng.uniform(26, 47)
                outline.extend((hx+math.cos(angle)*r, hy+math.sin(angle)*r))
            self.cv.create_polygon(*outline, fill="#18252e",
                                   outline="#87b1c5", width=3)
            for k in range(8):
                a = k * math.tau / 8
                self.cv.create_line(hx+math.cos(a)*28, hy+math.sin(a)*28,
                                    hx+math.cos(a)*58, hy+math.sin(a)*58,
                                    fill="#6e3a3a", width=2)
        for name, age in self.regen_stage.items():
            x, y = self.socket(name)
            phase = age // 23
            color = ("#f0e8d5", "#a82732", "#d87e80", self.fur_color)[min(3, phase)]
            radius = 5 + min(20, age*.22)
            target.create_oval(x+ox-radius, y+oy-radius, x+ox+radius, y+oy+radius,
                               fill=color, outline="#333333")

        for x, y, vx, vy, life, radius, oldx, oldy in self.blood_trails:
            color = "#a8162a" if life % 3 else "#df3146"
            target.create_line(oldx+ox, oldy+oy, x+ox, y+oy,
                               fill=color, width=max(1, radius*.7))
            target.create_oval(x+ox-radius, y+oy-radius,
                               x+ox+radius, y+oy+radius,
                               fill=color, outline="")
        for x, y, vx, vy, life, size, angle, spin in self.glass_motion:
            points = []
            for k in range(3):
                a = angle + k*math.tau/3
                points.extend((x+ox+size*math.cos(a),
                               y+oy+size*math.sin(a)))
            target.create_polygon(*points, fill="#b9e4f2",
                                  outline="#f4fcff", width=1)
        for p in self.parts:
            target.create_oval(p[0] + ox - 3, p[1] + oy - 3,
                               p[0] + ox + 3, p[1] + oy + 3,
                               fill=BLOOD, outline="")

    def loop(self):
        if not self.characters:
            self.cv.delete("all")
            self.roam_cv.delete("all")
            self.parts_cv.delete("all")
            self.root.after(16, self.loop)
            return
        selected = self.active_character
        self.save_character(selected)
        for i in range(len(self.characters)):
            self.load_character(i)
            self._multi_sim = i != 0
            self.step()
            self.save_character(i)
        self.collide_gillas()
        for particle in self.crush_debris:
            particle[0] += particle[2]
            particle[1] += particle[3]
            particle[2] *= .97
            particle[3] += .3
            particle[4] -= 1
        self.crush_debris = [p for p in self.crush_debris if p[4] > 0]

        order = [i for i in range(len(self.characters)) if i != selected] + [selected]
        self._any_outside_this_frame = False
        for j, i in enumerate(order):
            self.load_character(i)
            self._multi_render = j != 0
            self.draw()
            self.save_character(i)
        left, top, right, bottom = self.window_bounds()
        for px, py, vx, vy, life, radius, color in self.crush_debris:
            outside = not (left <= px <= right and top <= py <= bottom)
            canvas = self.parts_cv if outside else self.cv
            ox = 0 if outside else -left
            oy = 0 if outside else -top
            canvas.create_oval(px+ox-radius, py+oy-radius,
                               px+ox+radius, py+oy+radius,
                               fill=color, outline="#7c1020")
            if outside:
                self._any_outside_this_frame = True

        any_roaming = any(c["roam"] for c in self.characters)
        if any_roaming:
            self.roam_win.deiconify()
            self.roam_win.lift()
        elif self.roam_win.winfo_viewable():
            self.roam_win.withdraw()
        if self._any_outside_this_frame:
            self.parts_win.deiconify()
            self.parts_win.lift()
        elif self.parts_win.winfo_viewable():
            self.parts_win.withdraw()
        self.active_character = selected
        self.load_character(selected)
        self._multi_sim = self._multi_render = False
        self.root.after(16, self.loop)

if __name__ == "__main__":
    root = tk.Tk()
    Gilla(root)
    root.mainloop()
