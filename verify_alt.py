#!/usr/bin/env python3
"""verify_alt.py -- driver for the exact certificates C0-C6 of NOTE.pdf.

Usage:  python3 verify_alt.py      (exit code 0 iff ALL certificates C0-C6 pass; about 30-45 s wall clock)

Part 1 (pure Python, no dependencies): facts (G1)-(G4) about G10 = C5[K2bar] by brute force.
Part 2: every computational certificate of NOTE.pdf is recomputed from scratch by `verify_alt_sage.py`
        (SageMath + GAP via `sage -python` or `SAGE_PYTHON`).  The certificates are split into independent tasks

            c0 | c1:<idx> | c2:<degree 10..100> | c3:<degree 10..50> | c4 | c5p:<r> | c6:<n>:<b>:<part>:<nparts>

        which are handed out to a few single-threaded worker processes (default 6; override with the
        environment variable VERIFY_ALT_WORKERS).  Each task asserts its own certificate; this driver then
        checks that EVERY task of the fixed list below reported success exactly once and re-checks the global
        totals (907 primitive groups, 111 searched, 2 systems = HS and HS:2; the 14 named quotient groups; 29
        cover groups; 10 affine groups).  Nothing is cached or skipped: a missing, failed or timed-out task
        makes the driver exit 1.
"""
from __future__ import annotations

import itertools
import json
import os
import selectors
import shutil
import subprocess
import sys
import time
from pathlib import Path

# ----------------------------------------------------------------------------------------------------------
# Part 1: pure-Python facts about G10
# ----------------------------------------------------------------------------------------------------------


def g10_facts() -> None:
    V = [(i, s) for i in range(5) for s in range(2)]
    adj = {(u, v): (u[0] - v[0]) % 5 in (1, 4) for u in V for v in V}
    assert all(sum(adj[u, v] for v in V) == 4 for u in V)
    assert sum(adj.values()) == 40  # 20 edges

    def connected(rel) -> bool:
        seen, todo = {V[0]}, [V[0]]
        while todo:
            x = todo.pop()
            for y in V:
                if y not in seen and y != x and rel(x, y):
                    seen.add(y)
                    todo.append(y)
        return len(seen) == 10

    assert connected(lambda x, y: adj[x, y]) and connected(lambda x, y: not adj[x, y])  # (G1)
    # Aut(G) by brute force over images of a base: count automorphisms via backtracking
    order = 0
    stab_twin = 0

    def extend(img: dict) -> None:
        nonlocal order, stab_twin
        if len(img) == 10:
            order += 1
            if img[V[0]] == V[0] and img[V[1]] == V[1]:
                stab_twin += 1
            return
        x = V[len(img)]
        used = set(img.values())
        for y in V:
            if y not in used and all(adj[x, z] == adj[y, img[z]] for z in img):
                img[x] = y
                extend(img)
                del img[x]

    extend({})
    assert order == 320 and stab_twin == 32  # (G2): stabiliser of the ordered twin pair ((0,0),(0,1))
    N = [v for v in V if adj[V[0], v]]
    assert N == [v for v in V if adj[V[1], v]] and len(N) == 4
    assert not any(adj[a, b] for a in N for b in N)  # common neighbourhood independent => K_{2,4}
    # (G3): twin non-edges have 4 common neighbours, the other 20 non-edges have 2
    cn = sorted(sum(adj[u, w] and adj[v, w] for w in V) for u, v in itertools.combinations(V, 2) if not adj[u, v])
    assert cn == [2] * 20 + [4] * 5
    # (G4): neither adjacency nor non-adjacency(-or-equality) is transitive
    assert any(adj[a, b] and adj[b, c] and a != c and not adj[a, c] for a in V for b in V for c in V)
    assert any((not adj[a, b]) and (not adj[b, c]) and adj[a, c] for a in V for b in V for c in V)


# ----------------------------------------------------------------------------------------------------------
# Part 2: the fixed task list (the complete set of certificates) and the global checks
# ----------------------------------------------------------------------------------------------------------

C5P_R = (10, 15, 21, 22, 23, 24, 28, 31, 36, 40, 50)
# (n, b) -> number of parts (the SmallGroup ids k of order 2^n b are split by k mod nparts)
C6_PARTS = {(4, 2): 1, (4, 3): 1, (4, 4): 2, (4, 5): 1, (4, 6): 2, (5, 2): 2, (5, 3): 2}
C6_CASES = ((4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 2), (5, 3))
TASKS = (
    ["c0", "c1:3", "c1:4"]
    + [f"c2:{m}" for m in range(10, 101)]
    + [f"c3:{r}" for r in range(10, 51)]
    + ["c4"]
    + [f"c5p:{r}" for r in C5P_R]
    + [f"c6:{n}:{b}:{part}:{k}" for (n, b), k in C6_PARTS.items() for part in range(k)]
)
assert set(C6_PARTS) == set(C6_CASES)
assert len(TASKS) == len(set(TASKS)) == 3 + 91 + 41 + 1 + 11 + 11

# Rough single-core costs in seconds; used ONLY to hand out the long tasks first (no effect on what is checked).
COST = {
    "c5p:10": 25, "c2:100": 12, "c6:5:2:1:2": 10, "c6:4:6:0:2": 10, "c6:5:3:1:2": 9, "c6:4:4:1:2": 6,
    "c2:64": 6, "c1:4": 5, "c5p:21": 5, "c1:3": 5, "c6:4:6:1:2": 5, "c6:5:3:0:2": 4, "c5p:28": 4, "c5p:36": 4,
    "c5p:40": 4, "c6:4:4:0:2": 3, "c6:5:2:0:2": 3, "c2:81": 3, "c2:63": 3, "c2:36": 3, "c4": 3, "c5p:22": 3,
    "c6:4:5:0:1": 2, "c6:4:3:0:1": 2, "c5p:23": 2, "c5p:24": 2, "c5p:31": 2, "c6:4:2:0:1": 1, "c5p:50": 1,
    "c5p:15": 1,
}

EXPECTED_NAMED = {  # (r, |P|): the 14 non-alternating, non-symmetric survivors of Step 1 (Certificate C3)
    (15, 20160), (16, 322560), (21, 40320), (21, 120960), (22, 443520), (22, 887040), (23, 10200960),
    (24, 244823040), (28, 1451520), (31, 9999360), (32, 319979520), (36, 1451520), (40, 12130560), (50, 235200),
}
# C5: per socle degree r, the complete list of (b, class of index-r maximal subgroups, |X|, number of groups W)
C5P_EXPECTED = {
    10: [(9, 1, 1814400, 5)], 15: [], 21: [(3, 1, 60480, 4), (3, 2, 60480, 4)], 22: [], 23: [], 24: [],
    28: [(2, 1, 1451520, 2)], 31: [], 36: [(2, 1, 1451520, 2)],
    40: [(2, 1, 12130560, 2), (2, 2, 12130560, 2)], 50: [(2, 1, 58800, 8)],
}
# C6: per (n, b), the SmallGroup ids k of the groups D = SmallGroup(2^n b, k) with a subgroup GL(n,2) <= Aut(D)
# (one entry per Aut(D)-class of such subgroups, i.e. per group W = D:Y tested)
C6_EXPECTED_D = {(4, 2): [51], (4, 3): [52], (4, 4): [260, 267, 267], (4, 5): [52], (4, 6): [230, 231],
                 (5, 2): [267], (5, 3): [231]}


def global_checks(res: dict) -> list[str]:
    """res: task name -> result object of a successful task.  Raises AssertionError on any discrepancy."""
    assert set(res) == set(TASKS), sorted(set(TASKS) ^ set(res))
    out = []
    # C0
    assert res["c0"] == {"aut": 320}
    # C1: HS (index 3) and Aut(HS graph) = HS:2 (index 4)
    for idx, order, gam, k in ((3, 44352000, 640, 2), (4, 88704000, 1280, 4)):
        r = res[f"c1:{idx}"]
        assert (r["idx"], r["order"], r["Gamma"], r["K"], r["copies"]) == (idx, order, gam, k, 90), r
        assert r["lift_orders"] == [4] * k, r
    out.append("C1: HS and HS:2: 90 copies through a twin non-edge, one orbit, EPPA holds, all lifts of tau_all "
               "have order 4")
    # C2: primitive census of degree 10..100
    rows = []
    for m in range(10, 101):
        r = res[f"c2:{m}"]
        assert r["m"] == m and len(r["rows"]) == r["nr"]
        assert [(x["m"], x["i"]) for x in r["rows"]] == [(m, i) for i in range(1, r["nr"] + 1)]
        rows.extend(r["rows"])
    assert len(rows) == 907, len(rows)
    assert all(x["verdict"] in ("skip:960", "skip:2-transitive", "none", "SYSTEM") for x in rows)
    assert all(x["order"] % 960 != 0 for x in rows if x["verdict"] == "skip:960")
    assert all(x["order"] % 960 == 0 for x in rows if x["verdict"] != "skip:960")
    tested = [x for x in rows if x["verdict"] in ("none", "SYSTEM")]
    assert len(tested) == 111 and sum(x["pairs"] for x in tested) == 308
    assert all((x["verdict"] == "SYSTEM") == bool(x["systems"]) for x in tested)
    hits = [x for x in tested if x["verdict"] == "SYSTEM"]
    assert [(x["m"], x["i"], x["order"]) for x in hits] == [(100, 3, 44352000), (100, 4, 88704000)], hits
    for x in hits:
        assert len(x["systems"]) == 1 and x["systems"][0]["e_val"] == 22 and x["systems"][0]["n_val"] == 77
    n960 = sum(x["verdict"] == "skip:960" for x in rows)
    n2t = sum(x["verdict"] == "skip:2-transitive" for x in rows)
    out.append(f"C2: 907 primitive groups of degree 10..100: {n960} with 960 not dividing |W|, {n2t} 2-transitive, "
               f"111 searched (308 orbital pairs); systems only Prim(100,3) = HS and Prim(100,4) = HS:2, valency 22")
    # C3: Step 1 survivors
    named = set()
    for r0 in range(10, 51):
        r = res[f"c3:{r0}"]
        assert r["r"] == r0
        named |= {tuple(x) for x in r["named"]}
    assert named == EXPECTED_NAMED, named ^ EXPECTED_NAMED
    out.append("C3: Step 1 survivors of degree 10..50 are A_r, S_r and the 14 named 2-transitive groups")
    # C4
    lf = [tuple(x) for x in res["c4"]["lemmaF_classes"]]
    assert lf and all(b in (4, 6) for b, t, o in lf) and {t for b, t, o in lf if b == 4} <= {2, 3}
    out.append(f"C4: small group facts; Lemma F classes (b, t, |induced group|): {lf}")
    # C5: covers of the 11 non-abelian socles
    nW = 0
    for r0 in C5P_R:
        acts = res[f"c5p:{r0}"]
        assert sorted((a["b"], a["cls"], a["X"], a["nW"]) for a in acts) == C5P_EXPECTED[r0], (r0, acts)
        assert all(a["systems"] == 0 and a["r"] == r0 for a in acts)
        nW += sum(a["nW"] for a in acts)
    assert nW == 5 + 8 + 2 + 2 + 4 + 8, nW
    out.append(f"C5: {nW} groups W over the 11 non-abelian socles (A10/90: 5, SL(3,4)/63: 4+4 for the two "
               f"classes, PSp(6,2)/56: 2 and /72: 2, SL(4,3)/80: 2+2 for the two classes, PSL(2,49)/100: 8), "
               f"no system")
    # C6: affine case
    cases = {}
    for (n, b), nparts in C6_PARTS.items():
        parts = [res[f"c6:{n}:{b}:{part}:{nparts}"] for part in range(nparts)]
        nD = parts[0]["nD"]
        assert all((x["n"], x["b"], x["order"], x["nD"], x["systems"]) == (n, b, 2 ** n * b, nD, 0) for x in parts)
        # the parts cover every SmallGroup(2^n b, k), k = 1..nD, exactly once
        assert sorted(k for x in parts for k in x["ks"]) == list(range(1, nD + 1)), (n, b)
        cases[(n, b)] = [tuple(t) for x in parts for t in x["tested"]]
        assert sorted(t[0] for t in cases[(n, b)]) == C6_EXPECTED_D[(n, b)], (n, b, cases[(n, b)])
        assert all(t[1] == 2 ** n * b * {4: 20160, 5: 9999360}[n] for t in cases[(n, b)])
    assert set(cases) == set(C6_CASES)
    nw6 = sum(len(v) for v in cases.values())
    assert nw6 == 10, nw6
    out.append(f"C6: {nw6} groups W = D:Y over (n,b) in {sorted(cases)}, no system")
    return out


# ----------------------------------------------------------------------------------------------------------
# worker pool (single-threaded driver; each worker runs verify_alt_sage.py --worker under Sage Python)
# ----------------------------------------------------------------------------------------------------------


def find_sage_cmd() -> list[str] | None:
    if os.environ.get("SAGE_PYTHON"):
        return [os.environ["SAGE_PYTHON"]]
    sage_bin = shutil.which("sage")
    if sage_bin:
        return [sage_bin, "-python"]
    return None


def run_pool(sage_cmd: list[str], script: Path, nworkers: int, deadline: float, verbose: bool) -> tuple[dict, str | None]:
    """Run all TASKS.  Returns (results, error); error is None iff every task succeeded."""
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", PYTHONUNBUFFERED="1")
    queue = sorted(TASKS, key=lambda t: -COST.get(t, 0.3))
    results: dict = {}
    sel = selectors.DefaultSelector()
    workers = []
    for w in range(nworkers):
        p = subprocess.Popen([*sage_cmd, str(script), "--worker"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, env=env)
        os.set_blocking(p.stdout.fileno(), False)
        st = {"id": w, "proc": p, "buf": b"", "task": None, "tail": []}
        workers.append(st)
        sel.register(p.stdout, selectors.EVENT_READ, st)
    error = None
    t0 = time.time()

    def give(st) -> None:
        if queue:
            st["task"] = queue.pop(0)
            st["proc"].stdin.write((st["task"] + "\n").encode())
            st["proc"].stdin.flush()
        else:
            st["task"] = None
            try:
                st["proc"].stdin.write(b"quit\n")
                st["proc"].stdin.flush()
                st["proc"].stdin.close()
            except OSError:
                pass

    open_workers = nworkers
    while open_workers and error is None:
        left = deadline - time.time()
        if left <= 0:
            error = f"timeout; unfinished: {sorted(set(TASKS) - set(results))[:12]}"
            break
        for key, _ in sel.select(timeout=min(left, 5.0)):
            st = key.data
            chunk = os.read(key.fileobj.fileno(), 1 << 16)
            if not chunk:  # EOF: worker exited
                sel.unregister(key.fileobj)
                open_workers -= 1
                if st["task"] is not None:
                    error = f"worker {st['id']} died during task {st['task']}: " + " | ".join(st["tail"][-8:])
                elif queue and open_workers == 0:
                    error = "all workers exited with tasks left"
                continue
            st["buf"] += chunk
            *lines, st["buf"] = st["buf"].split(b"\n")
            for raw in lines:
                line = raw.decode("utf-8", "replace")
                st["tail"] = (st["tail"] + [line])[-12:]
                if line == "WORKER READY":
                    give(st)
                elif line.startswith("TASKRESULT "):
                    rec = json.loads(line[len("TASKRESULT "):])
                    if rec["task"] != st["task"] or rec["task"] in results:
                        error = f"unexpected result line from worker {st['id']}: {line[:200]}"
                        break
                    if not rec["ok"]:
                        error = f"task {rec['task']} FAILED: {rec.get('error')} :: " + " | ".join(st["tail"][-10:])
                        break
                    results[rec["task"]] = rec["result"]
                    print(f"[{time.time() - t0:6.1f}s] w{st['id']} task {rec['task']:<8} ok ({rec['dt']} s)", flush=True)
                    give(st)
                elif verbose:
                    print(f"    w{st['id']}| {line}", flush=True)
            if error:
                break
    for st in workers:
        p = st["proc"]
        if error is not None and p.poll() is None:
            p.kill()
        try:
            p.wait(timeout=10)
        except subprocess.TimeoutExpired:
            p.kill()
    if error is None and set(results) != set(TASKS):
        error = f"missing tasks: {sorted(set(TASKS) - set(results))[:12]}"
    return results, error


def main() -> int:
    t0 = time.time()
    g10_facts()
    print("Part 1 (pure Python G10 facts): PASS", flush=True)
    here = Path(__file__).resolve().parent
    sage_cmd = find_sage_cmd()
    if sage_cmd is None:
        print("sage not found on PATH (set SAGE_PYTHON=/path/to/sage-python)", file=sys.stderr)
        return 2
    ncpu = os.cpu_count() or 2
    nworkers = int(os.environ.get("VERIFY_ALT_WORKERS", "0")) or min(6, max(2, ncpu - 2))
    budget = float(os.environ.get("VERIFY_ALT_BUDGET_SEC", "600"))
    verbose = os.environ.get("VERIFY_ALT_QUIET", "") == ""
    print(f"Part 2: {len(TASKS)} certificate tasks on {nworkers} SageMath/GAP workers", flush=True)
    results, error = run_pool(sage_cmd, here / "verify_alt_sage.py", nworkers, t0 + budget, verbose)
    if error is not None:
        print(f"verify_alt: FAIL ({error})", flush=True)
        return 1
    try:
        summary = global_checks(results)
    except AssertionError as exc:
        print(f"verify_alt: FAIL (global check: {exc!r})", flush=True)
        return 1
    for line in summary:
        print("  " + line, flush=True)
    print(f"ALL CERTIFICATES PASS ({len(TASKS)} tasks, {time.time() - t0:.1f} s)", flush=True)
    print("verify_alt: ALL CERTIFICATES PASS", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
