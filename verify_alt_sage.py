#!/usr/bin/env python3
"""verify_alt_sage.py -- exact certificates C0-C6 for NOTE.pdf (eppa(G10) = 100 < autCeppa(G10)).

Run by verify_alt.py under SageMath Python (SageMath 10.10 + GAP 4 via libgap; GAP libraries primgrp, transgrp,
smallgrp, atlasrep).  Each process is single-threaded.  Two modes:

  sage -python verify_alt_sage.py --worker     read task names from stdin, one per line; for each task print one
                                            line `TASKRESULT <json>` (ok / result / dt).  Used by verify_alt.py,
                                            which runs several workers side by side and checks the totals.
  sage -python verify_alt_sage.py <task> ...   run the named tasks in this process (debugging).

Tasks (the complete list is built in verify_alt.py; nothing is cached, every task recomputes from scratch):
  c0 | c1:<idx> | c2:<degree> | c3:<degree> | c4 | c5p:<r> | c6:<n>:<b>:<part>:<nparts>
"""
from __future__ import annotations

import os
import sys
import time
from itertools import combinations

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from sage.all import Graph, libgap  # noqa: E402

_GAP_SRC = r"""
MGR_OrbitalData := function(W, m)
  local S1, orbs, idx, i, y, M, x, t, tinv, sp;
  S1 := Stabilizer(W, 1);
  orbs := Orbits(S1, [2..m]);
  idx := ListWithIdenticalEntries(m, 0);
  for i in [1..Length(orbs)] do for y in orbs[i] do idx[y] := i; od; od;
  M := [];
  M[1] := ShallowCopy(idx);
  for x in [2..m] do
    t := RepresentativeAction(W, 1, x);
    tinv := t^-1;
    M[x] := List([1..m], y -> idx[y^tinv]);
  od;
  sp := List([1..Length(orbs)], i -> M[orbs[i][1]][1] = i);
  return rec(M := M, reps := List(orbs, o -> o[1]), sizes := List(orbs, Length), sp := sp);
end;
"""
import tempfile  # noqa: E402

with tempfile.NamedTemporaryFile("w", suffix=".g", delete=False) as _f:
    _f.write(_GAP_SRC)
libgap.eval(f'Read("{_f.name}");')
os.unlink(_f.name)
OrbitalData = libgap.function_factory("MGR_OrbitalData")
FAIL = libgap.eval("fail")

G10 = Graph("Ir@jSqW@w")
assert G10.order() == 10 and G10.size() == 20 and G10.automorphism_group(order=True, return_group=False) == 320


def orbital_data(W, m):
    d = OrbitalData(W, m)
    M = [[int(x) for x in row] for row in d["M"]]
    reps = [int(x) for x in d["reps"]]
    sizes = [int(x) for x in d["sizes"]]
    sp = [bool(x) for x in d["sp"]]
    return M, reps, sizes, sp


def g10_copies(M, m, e, n, y0):
    """All 10-sets A (0-based) containing 0 and y0 as a twin pair, with (A, orbital e) ~ G10 (classes 0..4 in
    cyclic order, class 0 = {0,y0}) and all non-edges in orbital n.  M is the 0-based orbital matrix."""
    R0, Ry = M[0], M[y0]
    if R0[y0] != n:
        return set()
    C = [x for x in range(m) if R0[x] == e and Ry[x] == e]
    tw = [(a, ap) for a, ap in combinations(C, 2) if M[a][ap] == n]
    copies = set()
    for a, ap in tw:
        Ma, Map = M[a], M[ap]
        for d, dp in tw:
            if d <= a:
                continue
            if not (Ma[d] == n and Ma[dp] == n and Map[d] == n and Map[dp] == n):
                continue
            Md, Mdp = M[d], M[dp]
            C2 = [x for x in range(m) if Ma[x] == e and Map[x] == e and R0[x] == n and Ry[x] == n
                  and Md[x] == n and Mdp[x] == n]
            C3 = [x for x in range(m) if Md[x] == e and Mdp[x] == e and R0[x] == n and Ry[x] == n
                  and Ma[x] == n and Map[x] == n]
            p2 = [(b, bp) for b, bp in combinations(C2, 2) if M[b][bp] == n]
            p3 = [(c, cp) for c, cp in combinations(C3, 2) if M[c][cp] == n]
            for b, bp in p2:
                Mb, Mbp = M[b], M[bp]
                for c, cp in p3:
                    if Mb[c] == e and Mb[cp] == e and Mbp[c] == e and Mbp[cp] == e:
                        copies.add(frozenset((0, y0, a, ap, d, dp, b, bp, c, cp)))
    return copies


def check_copy_is_g10(M, e, n, A):
    H = Graph()
    H.add_vertices(A)
    for x, y in combinations(A, 2):
        if M[x][y] == e:
            H.add_edge(x, y)
        else:
            assert M[x][y] == n
    assert H.is_isomorphic(G10)
    return H


def eppa_ok(W, H1, A1):
    """Exact EPPA test: H1 = graph on the 1-based 10-set A1 (edges = Oe pairs); W preserves Oe."""
    Gamma = libgap.Stabilizer(W, A1, libgap.OnSets)
    if int(libgap.Size(libgap.Action(Gamma, A1))) != 320:
        return False, "k=10"
    for k in range(2, 10):
        classes = {}
        for orb in libgap.Orbits(Gamma, libgap.Combinations(A1, k), libgap.OnSets):
            S = [int(x) for x in orb[0]]
            sub = H1.subgraph(S)
            can, cert = sub.canonical_label(certificate=True)
            key = can.graph6_string()
            tup = [None] * k
            for v, pos in cert.items():
                tup[pos] = int(v)
            if key not in classes:
                classes[key] = tup
                aut = int(sub.automorphism_group(order=True, return_group=False))
                stab = libgap.Stabilizer(W, S, libgap.OnSets)
                if int(libgap.Size(libgap.Action(stab, S))) != aut:
                    return False, f"k={k} aut"
            else:
                if libgap.RepresentativeAction(W, classes[key], tup, libgap.OnTuples) == FAIL:
                    return False, f"k={k} orbit"
    return True, "EPPA"


def find_systems(W, m, use_filters=True, verbose=False):
    """Return (list of systems, stats).  Each system: dict(e_val, n_val, A (1-based), Gamma, K)."""
    M, reps, sizes, sp = orbital_data(W, m)
    order = int(libgap.Size(W))
    stats = {"rank": len(reps) + 1, "pairs": 0, "pairs_searched": 0, "copies": 0, "copy_orbits": 0}
    systems = []
    spi = [i for i in range(len(reps)) if sp[i]]
    for e in spi:
        for n in spi:
            if e == n:
                continue
            stats["pairs"] += 1
            if use_filters:
                # exact necessary conditions (PROOF Lemma 5 + valencies of G10)
                if sizes[e] < 4 or sizes[n] < 5:
                    continue
                if (order // (m * sizes[n])) % 96 != 0:
                    continue
            stats["pairs_searched"] += 1
            y0 = reps[n] - 1
            M0 = [[x for x in row] for row in M]
            copies = g10_copies(M0, m, e + 1, n + 1, y0)
            stats["copies"] += len(copies)
            if not copies:
                continue
            sets1 = [sorted(x + 1 for x in A) for A in copies]
            St = libgap.Stabilizer(W, [1, y0 + 1], libgap.OnSets)
            orbs = libgap.Orbits(St, sets1, libgap.OnSets)
            stats["copy_orbits"] += len(orbs)
            for orb in orbs:
                A1 = [int(x) for x in orb[0]]
                H0 = check_copy_is_g10(M, e + 1, n + 1, [x - 1 for x in A1])
                H1 = H0.relabel({x - 1: x for x in A1}, inplace=False)
                ok, why = eppa_ok(W, H1, A1)
                if verbose:
                    print(f"      pair(e_val={sizes[e]}, n_val={sizes[n]}) copy {A1}: {why}", flush=True)
                if ok:
                    Gam = libgap.Stabilizer(W, A1, libgap.OnSets)
                    Kp = libgap.Stabilizer(W, A1, libgap.OnTuples)
                    systems.append({"e_val": sizes[e], "n_val": sizes[n], "A": A1,
                                    "Gamma": int(libgap.Size(Gam)), "K": int(libgap.Size(Kp))})
    return systems, stats


def tau_all_lift_orders(W, m, A1, e_orb_graph):
    """Orders of all elements of Stab_W(A1) inducing tau_all (swap of each twin pair) on A1."""
    H = e_orb_graph
    twins = {}
    for x in A1:
        for y in A1:
            if x != y and not H.has_edge(x, y) and set(H.neighbors(x)) == set(H.neighbors(y)):
                twins[x] = y
    assert len(twins) == 10
    Gam = libgap.Stabilizer(W, A1, libgap.OnSets)
    img = [twins[x] for x in A1]
    g = libgap.RepresentativeAction(Gam, A1, img, libgap.OnTuples)
    assert g != FAIL
    Kp = libgap.Stabilizer(W, A1, libgap.OnTuples)
    return sorted(int(libgap.Order(g * k)) for k in libgap.Elements(Kp)), int(libgap.Size(Kp))




import json  # noqa: E402

T0 = time.time()


def log(*a):
    print(f"[{time.time()-T0:7.1f}s]", *a, flush=True)


def stage_c0():
    """Facts (G1)-(G4) about G10."""
    G = G10
    assert G.is_connected() and G.complement().is_connected()
    A = G.automorphism_group()
    assert A.order() == 320
    twins = [(u, v) for u in G for v in G if u < v and not G.has_edge(u, v)
             and set(G.neighbors(u)) == set(G.neighbors(v))]
    assert len(twins) == 5
    u, v = twins[0]
    N = G.neighbors(u)
    assert len(N) == 4 and G.subgraph(N).size() == 0
    assert A.stabilizer(u).stabilizer(v).order() == 32
    nonedges = [(a, b) for a in G for b in G if a < b and not G.has_edge(a, b)]
    assert len(nonedges) == 25
    orbs = A.orbits() if False else None  # noqa: F841
    # Aut(G) not transitive on non-edges: twin non-edges have 4 common neighbours, others 2
    cn = sorted({len(set(G.neighbors(a)) & set(G.neighbors(b))) for a, b in nonedges})
    assert cn == [2, 4]
    # adjacency / non-adjacency are not equivalence relations
    assert not all(G.subgraph(c).is_clique() for c in G.connected_components())
    Gc = G.complement()
    assert not all(Gc.subgraph(c).is_clique() for c in Gc.connected_components())
    log("STAGE c0 PASS")
    return {"aut": 320}


def stage_c1(which):
    """Higman-Sims: one orbit of G10 copies, EPPA, all lifts of tau_all have order 4.
    which = 3: HS = Prim(100,3); which = 4: HS:2 = Aut(Higman-Sims graph) = Prim(100,4)."""
    for idx, order, gam, k in ((3, 44352000, 640, 2), (4, 88704000, 1280, 4)):
        if idx != which:
            continue
        W = libgap.PrimitiveGroup(100, idx)
        assert int(libgap.Size(W)) == order
        systems, stats = find_systems(W, 100, use_filters=False)
        log("Prim(100,%d)" % idx, stats, systems)
        assert stats["copy_orbits"] == 1 and stats["copies"] == 90
        assert len(systems) == 1
        s = systems[0]
        assert (s["e_val"], s["n_val"], s["Gamma"], s["K"]) == (22, 77, gam, k)
        # the valency-22 orbital graph is SRG(100,22,0,6) and its automorphism group is Prim(100,4)
        M, reps, sizes, sp = orbital_data(W, 100)
        e = sizes.index(22) + 1
        H = Graph([(x + 1, y + 1) for x in range(100) for y in range(x) if M[x][y] == e])
        assert H.is_strongly_regular(parameters=True) == (100, 22, 0, 6)
        assert H.automorphism_group(order=True, return_group=False) == 88704000
        # the valency-22 orbital graphs of Prim(100,3) and Prim(100,4) are isomorphic (the Higman-Sims graph)
        M4, reps4, sizes4, sp4 = orbital_data(libgap.PrimitiveGroup(100, 4), 100)
        e4 = sizes4.index(22) + 1
        H4 = Graph([(x + 1, y + 1) for x in range(100) for y in range(x) if M4[x][y] == e4])
        assert H.is_isomorphic(H4)
        orders, ksz = tau_all_lift_orders(W, 100, s["A"], H.subgraph(s["A"]))
        log("  orders of all lifts of tau_all:", orders)
        assert orders == [4] * k
        # number of copies: 3850 non-edges * 90 / 5 = 69300 = |W| / |Gamma|
        assert order // gam == 69300 == 3850 * 90 // 5
        log(f"STAGE c1 idx={idx} PASS")
        return {"idx": idx, "order": order, "Gamma": gam, "K": k, "lift_orders": orders, "copies": stats["copies"]}
    raise ValueError(which)


def stage_c2(m):
    """Primitive census for one degree m: one row per primitive group of degree m (all of them; the only groups
    not searched are skipped by two exact tests: 960 does not divide |W| (Lemma 5), or W is 2-transitive (then W
    has a single non-diagonal orbital, so no two distinct orbitals Oe != On exist))."""
    rows = []
    nr = int(libgap.NrPrimitiveGroups(m))
    for i in range(1, nr + 1):
        W = libgap.PrimitiveGroup(m, i)
        assert bool(libgap.IsTransitive(W, libgap.eval(f"[1..{m}]")))
        order = int(libgap.Size(W))
        rec = {"m": m, "i": i, "order": order}
        if order % 960 != 0:
            rec["verdict"] = "skip:960"
        elif int(libgap.Transitivity(W, libgap.eval(f"[1..{m}]"))) >= 2:
            rec["verdict"] = "skip:2-transitive"
        else:
            t = time.time()
            systems, stats = find_systems(W, m)
            rec.update(stats)
            rec["systems"] = systems
            rec["verdict"] = "SYSTEM" if systems else "none"
            rec["dt"] = round(time.time() - t, 2)
            log(m, i, order, stats, rec["verdict"], rec["dt"])
        rows.append(rec)
    log(f"degree {m}: {nr} primitive groups done")
    return {"m": m, "nr": nr, "rows": rows}


EXPECTED_NAMED = {  # (r, |P|)
    (15, 20160), (16, 322560), (21, 40320), (21, 120960), (22, 443520), (22, 887040), (23, 10200960),
    (24, 244823040), (28, 1451520), (31, 9999360), (32, 319979520), (36, 1451520), (40, 12130560), (50, 235200),
}


def stage_c3(r0):
    """Step 1 survivors among the primitive groups of degree r0 (10 <= r0 <= 50)."""
    from math import factorial
    named = set()
    for r in (r0,):
        nr = int(libgap.NrPrimitiveGroups(r))
        seen_alt = seen_sym = False
        for i in range(1, nr + 1):
            P = libgap.PrimitiveGroup(r, i)
            order = int(libgap.Size(P))
            if order % 960 != 0:
                continue
            if order == factorial(r):
                seen_sym = True
                continue
            if order == factorial(r) // 2:
                seen_alt = True
                continue
            M, reps, sizes, sp = orbital_data(P, r)
            surv = False
            for q in range(len(reps)):
                if not sp[q] or sizes[q] < 9:
                    continue
                if (order // (r * sizes[q])) % 96 != 0:
                    continue
                if len(reps) == 1:
                    cl = r
                else:
                    Q = Graph([(x, y) for x in range(r) for y in range(x) if M[x][y] == q + 1])
                    cl = Q.clique_number()
                if cl >= 10:
                    surv = True
                    log(f"  survivor r={r} i={i} |P|={order} rank={len(reps)+1} Qval={sizes[q]} clique={cl}")
                    assert len(reps) == 1, "non-2-transitive survivor!"
            if surv:
                named.add((r, order))
        assert seen_alt and seen_sym
    log(f"degree {r0} named survivors:", sorted(named))
    assert named == {x for x in EXPECTED_NAMED if x[0] == r0}, (r0, named)
    return {"r": r0, "nr": nr, "named": sorted(named)}


def stage_c4():
    """Small group facts used in Steps 2-3 of the imprimitive case."""
    ev = libgap.eval
    # r=15: P_j perfect of order 1344
    P = libgap.PrimitiveGroup(15, 4)
    S = libgap.Stabilizer(P, 1)
    assert int(libgap.Size(S)) == 1344 and bool(libgap.IsPerfectGroup(S))
    # r=16: P_j = GL(4,2) primitive on 15 points
    P = libgap.PrimitiveGroup(16, 11)
    S = libgap.Stabilizer(P, 1)
    assert int(libgap.Size(S)) == 20160 and bool(libgap.IsPrimitive(S, ev("[2..16]")))
    # r=21: every index-2 subgroup of P_j is transitive on the other 20 points
    for i, o in ((5, 40320), (7, 120960)):
        P = libgap.PrimitiveGroup(21, i)
        assert int(libgap.Size(P)) == o
        S = libgap.Stabilizer(P, 1)
        D = libgap.DerivedSubgroup(S)
        Q = libgap.FactorGroup(S, D)
        hom = libgap.NaturalHomomorphismByNormalSubgroup(S, D)
        n2 = 0
        for U in libgap.MaximalSubgroups(libgap.Image(hom)):
            if int(libgap.Index(libgap.Image(hom), U)) == 2:
                n2 += 1
                H = libgap.PreImage(hom, U)
                assert bool(libgap.IsTransitive(H, ev("[2..21]")))
        log(f"  r=21 i={i}: |P_j/P_j'|={libgap.Size(Q)}, index-2 subgroups: {n2}, all transitive on 20 points")
    # r=22,23,24: P_j primitive on r-1 points
    for r, i in ((22, 1), (22, 2), (23, 5), (24, 1)):
        P = libgap.PrimitiveGroup(r, i)
        S = libgap.Stabilizer(P, 1)
        assert bool(libgap.IsPrimitive(S, ev(f"[2..{r}]")))
    # transitive groups of degree 10 of order >= 9!/2 are A10, S10; of degree 9: A9, S9
    for b in (9, 10):
        big = [int(libgap.Size(libgap.TransitiveGroup(b, k))) for k in range(1, int(libgap.NrTransitiveGroups(b)) + 1)]
        from math import factorial
        assert sorted(x for x in big if x >= factorial(9) // 2) == [factorial(b) // 2, factorial(b)]
    # Lemma F classes: for b <= 6 list (b, t, |induced group|) over transitive L <= S_b, K normal in L,
    # L-classes of size t >= 2 of subgroups normal in K
    found = set()
    for b in range(2, 7):
        for k in range(1, int(libgap.NrTransitiveGroups(b)) + 1):
            L = libgap.TransitiveGroup(b, k)
            for Kb in libgap.NormalSubgroups(L):
                for Mm in libgap.NormalSubgroups(Kb):
                    cls = libgap.Orbit(L, Mm)
                    t = int(libgap.Length(cls))
                    if t >= 2:
                        act = libgap.Action(L, cls)
                        found.add((b, t, int(libgap.Size(act))))
    log("  Lemma F classes (b, t, |L^M|) for b<=6:", sorted(found))
    assert all(b in (4, 6) for b, t, o in found)
    assert {t for b, t, o in found if b == 4} <= {2, 3}
    # b = 6 (only r <= 16 has b >= 5): induced group order is not divisible by 7 and is < 20160
    assert all(o % 7 != 0 and o < 20160 for b, t, o in found)
    # |P_B| > b! for named survivors (Step 3)
    from math import factorial as fa
    for r, o in EXPECTED_NAMED:
        assert o // r > fa(100 // r), (r, o)
    log("STAGE c4 PASS")
    return {"lemmaF_classes": sorted(found)}




_GAP = r"""
# all subgroups W with X <= W <= N, up to N-conjugacy
MGR_Intermediate := function(N, X)
  local hom, Q, res, c;
  hom := NaturalHomomorphismByNormalSubgroup(N, X);
  Q := Image(hom);
  res := [];
  for c in ConjugacyClassesSubgroups(Q) do
    Add(res, PreImage(hom, Representative(c)));
  od;
  return res;
end;

# N_{Sym(m)}(X) for transitive X, via Aut(X): an automorphism phi of X with phi(X_1) = X_1 induces the
# permutation  X_1 g -> X_1 phi(g)  of the points; N is generated by X, these, and C_{Sym(m)}(X).
MGR_NormSym := function(X, m)
  local Xv, reps, A, inn, perms, a, c, C;
  Xv := Stabilizer(X, 1);
  reps := List([1..m], i -> RepresentativeAction(X, 1, i));
  A := AutomorphismGroup(X);
  inn := InnerAutomorphismsAutomorphismGroup(A);
  perms := [];
  for a in RightTransversal(A, inn) do
    c := RepresentativeAction(X, Image(a, Xv), Xv);
    if c <> fail then
      Add(perms, PermList(List([1..m], i -> 1^((Image(a, reps[i]))^c))));
    fi;
  od;
  C := Centralizer(SymmetricGroup(m), X);
  return ClosureGroup(X, Concatenation(perms, GeneratorsOfGroup(C)));
end;

# For a universal cover given as a perfect permutation group G (T = G/Z(G) simple):
# every class of maximal subgroups R of index r in T, Rhat = preimage, ALL subgroups of index 2..bmax in Rhat
# (up to Rhat-conjugacy), each as the transitive action of G on its cosets.
MGR_PermCoverActions := function(G, r, bmax)
  local Z, hom, Tb, res, R, Rhat, U, b, cls;
  if not IsPermGroup(G) then Error("permutation group expected"); fi;
  Z := Centre(G);
  hom := NaturalHomomorphismByNormalSubgroup(G, Z);
  Tb := Image(hom);
  if Size(Centre(Tb)) <> 1 or not IsSimpleGroup(Tb) then Error("G/Z is not simple"); fi;
  res := [];
  cls := Filtered(MaximalSubgroupClassReps(Tb), R -> Index(Tb, R) = r);
  for R in cls do
    Rhat := PreImage(hom, R);
    for U in LowIndexSubgroups(Rhat, bmax) do
      b := Index(Rhat, U);
      if b >= 2 then
        Add(res, rec(X := Image(FactorCosetAction(G, U)), b := b, cls := Position(cls, R)));
      fi;
    od;
  od;
  return rec(nclasses := Length(cls), sizeT := Size(Tb), sizeZ := Size(Z), acts := res);
end;

# Universal cover (4^2 x 3).L3(4) as a permutation group on 224 + 224 + 63 = 511 points: the derived subgroup
# of the subgroup of 4_1.L3(4) x 4_1.L3(4) x 3.L3(4) generated by (g_k, a lift of sigma(gbar_k), h_k), k = 1,2,
# where g_k, h_k are the ATLAS standard generators of the two covers, gbar_k the image of g_k in L3(4), and sigma
# an outer automorphism of L3(4) of order 3.  By construction it is a central extension of L3(4); the caller
# checks that it is perfect of order 48 |L3(4)|, which makes it the universal cover (|M(L3(4))| = 48).
MGR_L34Cover := function()
  local G1, G3, Z1, hom, T, gb, A, inn, s, lifts, gens, k, G, d1, d3;
  G1 := AtlasGroup("4_1.L3(4)");
  G3 := AtlasGroup("3.L3(4)");
  d1 := LargestMovedPoint(G1);
  d3 := LargestMovedPoint(G3);
  Z1 := Centre(G1);
  hom := NaturalHomomorphismByNormalSubgroup(G1, Z1);
  T := Image(hom);
  gb := List(GeneratorsOfGroup(G1), g -> Image(hom, g));
  A := AutomorphismGroup(T);
  inn := InnerAutomorphismsAutomorphismGroup(A);
  for s in RightTransversal(A, inn) do
    if not (s in inn) and (s^3 in inn) then
      lifts := List(gb, x -> PreImagesRepresentative(hom, Image(s, x)));
      gens := [];
      for k in [1..2] do
        Add(gens, GeneratorsOfGroup(G1)[k]
                  * (lifts[k] ^ MappingPermListList([1..d1], [d1+1..2*d1]))
                  * (GeneratorsOfGroup(G3)[k] ^ MappingPermListList([1..d3], [2*d1+1..2*d1+d3])));
      od;
      G := DerivedSubgroup(Group(gens));
      if Size(G) = 48 * Size(T) then
        return G;
      fi;
    fi;
  od;
  return fail;
end;

# 2.A10 as a permutation group on 2400 or 4800 points.
# Schur's double cover 2.S10 by generators and relations (t_i lifts the transposition (i,i+1), z central of
# order 2); H0 := the subgroup generated by the odd-order lifts of odd-order generators of PGammaL(2,8) <= A9
# (the odd-order lift of an element h of odd order k is hhat^(k+1) for any lift hhat); the action of 2.S10 on the
# cosets of H0 is a permutation group, and its derived subgroup restricted to one orbit is returned.  The caller
# checks that the result is perfect of order 2 |A10| with simple central quotient, which makes it 2.A10.
MGR_DoubleCoverA10 := function()
  local F, t, z, rels, i, j, G, tg, Hbar, gens, h, k, w, p, x, lift, H0, act, S, A, orb, cand;
  F := FreeGroup(10);
  t := GeneratorsOfGroup(F){[1..9]};
  z := GeneratorsOfGroup(F)[10];
  rels := [z^2];
  for i in [1..9] do Add(rels, Comm(z, t[i])); Add(rels, t[i]^2 / z); od;
  for i in [1..8] do Add(rels, (t[i]*t[i+1])^3 / z); od;
  for i in [1..9] do for j in [i+2..9] do Add(rels, (t[i]*t[j])^2 / z); od; od;
  G := F / rels;
  tg := GeneratorsOfGroup(G){[1..9]};
  # a word in the t_i lifting the permutation p of [1..10] (bubble sort: p = product of adjacent transpositions)
  lift := function(p)
    local w, q, i, moved;
    w := One(G);
    q := p;
    repeat
      moved := false;
      for i in [1..9] do
        if i^q > (i+1)^q then
          q := (i,i+1) * q;
          w := w * tg[i];
          moved := true;
        fi;
      od;
    until not moved;
    return w;   # (word of adjacent transpositions with product p or p^-1; either lifts a generator of <p>)
  end;
  Hbar := First(List([1..NrPrimitiveGroups(9)], k -> PrimitiveGroup(9, k)), X -> Size(X) = 1512);
  cand := Filtered(Elements(Hbar), x -> Order(x) in [7, 9]);
  gens := [];
  for x in cand do
    if Size(Group(Concatenation(gens, [x]))) > Size(Group(Concatenation(gens, [()]))) then Add(gens, x); fi;
    if Size(Group(gens)) = 1512 then break; fi;
  od;
  H0 := Subgroup(G, List(gens, h -> lift(h)^(Order(h)+1)));
  act := FactorCosetAction(G, H0);
  S := Image(act);
  A := DerivedSubgroup(S);
  orb := Orbit(A, 1);
  return Action(A, orb);
end;

# D:Y acting on the points of D (D by right multiplication, Y by automorphisms)
MGR_Holomorph := function(D, Ygens)
  local els, gensD, perms, a;
  els := AsSSortedList(D);
  gensD := GeneratorsOfGroup(D);
  perms := List(gensD, g -> PermList(List(els, x -> Position(els, x*g))));
  for a in Ygens do
    Add(perms, PermList(List(els, x -> Position(els, Image(a, x)))));
  od;
  return Group(perms);
end;
"""
with tempfile.NamedTemporaryFile("w", suffix=".g", delete=False) as _f2:
    _f2.write(_GAP)
libgap.eval(f'Read("{_f2.name}");')
os.unlink(_f2.name)
Intermediate = libgap.function_factory("MGR_Intermediate")
Holomorph = libgap.function_factory("MGR_Holomorph")
NormSym = libgap.function_factory("MGR_NormSym")
PermCoverActions = libgap.function_factory("MGR_PermCoverActions")


def test_family(X, m, tag):
    """All W with X <= W <= N_{Sym(m)}(X): no system.  Returns (#W, #systems)."""
    assert bool(libgap.IsTransitive(X, libgap.eval(f"[1..{m}]")))
    N = NormSym(X, m)
    assert bool(libgap.IsNormal(N, X))
    if int(libgap.Size(X)) <= 2 * 10**6 and m <= 90 and tag.startswith("r=10"):
        assert N == libgap.Normalizer(libgap.SymmetricGroup(m), X)  # cross-check of MGR_NormSym
    Ws = Intermediate(N, X)
    nsys = 0
    for W in Ws:
        systems, stats = find_systems(W, m)
        log(f"   {tag}: |X|={libgap.Size(X)} |N|={libgap.Size(N)} |W|={libgap.Size(W)} {stats} systems={len(systems)}")
        nsys += len(systems)
    return len(Ws), nsys


PERM_COVERS = {  # r -> (description, GAP expression for the universal cover as a perfect perm group, |T|, |M|)
    10: ("2.A10", "MGR_DoubleCoverA10()", 1814400, 2),
    15: ("2.A8", 'AtlasGroup("2.A8")', 20160, 2),
    21: ("(4^2x3).L3(4)", "MGR_L34Cover()", 20160, 48),
    22: ("12.M22", 'AtlasGroup("12.M22")', 443520, 12),
    23: ("M23", "PrimitiveGroup(23,5)", 10200960, 1),
    24: ("M24", "PrimitiveGroup(24,1)", 244823040, 1),
    28: ("2.S6(2)", 'AtlasGroup("2.S6(2)")', 1451520, 2),
    31: ("L5(2)", "PrimitiveGroup(31,10)", 9999360, 1),
    36: ("2.S6(2)", 'AtlasGroup("2.S6(2)")', 1451520, 2),
    40: ("SL(4,3)", "Action(SL(4,3), Filtered(Elements(GF(3)^4), v -> not IsZero(v)))", 6065280, 2),
    50: ("SL(2,49)", "Action(SL(2,49), Filtered(Elements(GF(49)^2), v -> not IsZero(v)))", 58800, 2),
}


def stage_c5p(r):
    """C5 for one socle, using a permutation representation of the universal cover."""
    name, expr, sizeT, sizeM = PERM_COVERS[r]
    G = libgap.eval(expr)
    assert G != FAIL
    assert bool(libgap.IsPerfectGroup(G)) and int(libgap.Size(G)) == sizeT * sizeM
    bmax = 100 // r
    res = PermCoverActions(G, r, bmax)
    assert int(res["sizeT"]) == sizeT and int(res["sizeZ"]) == sizeM and int(res["nclasses"]) >= 1
    acts = res["acts"]
    log(f"r={r} cover={name} |T|={sizeT} |M|={sizeM} classes of index-{r} maximal subgroups: {res['nclasses']}; "
        f"index-b (2<=b<={bmax}) subgroups of Rhat: {[(int(a['cls']), int(a['b'])) for a in acts]}")
    tot = 0
    out = []
    for a in acts:
        X = a["X"]
        b = int(a["b"])
        nW, nsys = test_family(X, r * b, f"r={r} b={b} cls={a['cls']}")
        tot += nsys
        out.append({"r": r, "b": b, "cls": int(a["cls"]), "X": int(libgap.Size(X)), "nW": nW, "systems": nsys})
    print("C5PRESULT", json.dumps({"r": r, "cover": name, "nclasses": int(res["nclasses"]), "acts": out,
                                   "systems": tot}), flush=True)
    assert tot == 0
    log(f"STAGE c5p r={r} PASS")
    return out


C6_CASES = ((4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 2), (5, 3))  # (n, b): |D| = 2^n b <= 100, b >= 2


def stage_c6(n, b, part, nparts):
    """All W = D:Y with |D| = 2^n b, Y <= Aut(D), Y ~ GL(n,2) (up to Aut(D)-conjugacy), over the groups
    D = SmallGroup(2^n b, k) with k = part (mod nparts); the driver checks that the parts cover every
    k in 1..NrSmallGroups(2^n b) exactly once."""
    assert (n, b) in C6_CASES and 0 <= part < nparts
    order = 2 ** n * b
    GLn = libgap.GL(n, 2)
    glsize = int(libgap.Size(GLn))
    tot = 0
    nD = int(libgap.NrSmallGroups(order))
    ks = [k for k in range(1, nD + 1) if k % nparts == part]
    tested = []
    for k in ks:
        D = libgap.SmallGroup(order, k)
        A = libgap.AutomorphismGroup(D)
        if int(libgap.Size(A)) % glsize != 0:
            continue
        nice = libgap.NiceMonomorphism(A)
        Ap = libgap.Image(nice)
        emb = libgap.IsomorphicSubgroups(Ap, libgap.Image(libgap.IsomorphismPermGroup(GLn)))
        log(f"n={n} b={b} D=SmallGroup({order},{k}) {libgap.StructureDescription(D)} |Aut|={libgap.Size(A)} "
            f"classes of GL({n},2) in Aut(D): {len(emb)}")
        for h in emb:
            Yp = libgap.Image(h)
            ygens = [libgap.PreImagesRepresentative(nice, g) for g in libgap.GeneratorsOfGroup(Yp)]
            W = Holomorph(D, ygens)
            assert int(libgap.Size(W)) == order * glsize
            systems, stats = find_systems(W, order)
            log(f"   W = D:Y |W|={libgap.Size(W)} {stats} systems={len(systems)}")
            tot += len(systems)
            tested.append((k, int(libgap.Size(W)), stats["rank"]))
    assert tot == 0
    log(f"STAGE c6 n={n} b={b} part {part}/{nparts} PASS")
    return {"n": n, "b": b, "order": order, "nD": nD, "ks": ks, "tested": tested, "systems": tot}


def run_task(name):
    p = name.split(":")
    if p[0] == "c0" and len(p) == 1:
        return stage_c0()
    if p[0] == "c1" and len(p) == 2:
        return stage_c1(int(p[1]))
    if p[0] == "c2" and len(p) == 2:
        return stage_c2(int(p[1]))
    if p[0] == "c3" and len(p) == 2:
        return stage_c3(int(p[1]))
    if p[0] == "c4" and len(p) == 1:
        return stage_c4()
    if p[0] == "c5p" and len(p) == 2:
        return stage_c5p(int(p[1]))
    if p[0] == "c6" and len(p) == 5:
        return stage_c6(int(p[1]), int(p[2]), int(p[3]), int(p[4]))
    raise ValueError(f"unknown task {name!r}")


def run_and_report(name):
    import traceback
    t = time.time()
    try:
        result = run_task(name)
        rec = {"task": name, "ok": True, "result": result, "dt": round(time.time() - t, 2)}
    except BaseException as exc:  # noqa: BLE001 -- any failure must surface as a failed certificate
        traceback.print_exc(file=sys.stdout)
        rec = {"task": name, "ok": False, "error": repr(exc), "dt": round(time.time() - t, 2)}
    print("TASKRESULT " + json.dumps(rec), flush=True)
    return rec["ok"]


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == "--worker":
        print("WORKER READY", flush=True)
        for line in sys.stdin:
            name = line.strip()
            if not name:
                continue
            if name == "quit":
                break
            run_and_report(name)
        return 0
    if len(sys.argv) < 2:
        print("usage: verify_alt_sage.py --worker | <task> ...   (normally run through verify_alt.py)")
        return 2
    ok = all([run_and_report(name) for name in sys.argv[1:]])
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
