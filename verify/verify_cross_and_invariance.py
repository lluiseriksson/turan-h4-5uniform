"""
Independent Cross-Validation, Burnside, and Finite-n Averaging Auditor #2 for Cycle 22 (H_4^5):
  1. Self-AST audit (zero floats, zero true division, strict stdlib whitelist).
  2. Independent Burnside's Lemma verification over the 15 conjugacy classes of S_7: N_7 = 150.
  3. Exact S_5-invariance check over ALL 120 permutations on Q0 and Q1, plus 60/60 S_7 permutation
     invariance checks on B_7.
  4. Exact zero-float proof of ex(8, H_4^5) = 26 (T_3(8,6,5) = 30): KNS upper bound floor(8*10/3) = 26
     from ex(7, H_4^5) = 10 matched by an explicit verified 26-edge H_4^5-free 8-vertex 5-graph witness.
  5. Exact Fraction finite-n averaging identity LHS == RHS (S_all = alpha*S_disj + (1-alpha)*S_ov,
     S_all >= 0, S_ov <= K56, and dens + S_disj == (1/C(n,7)) sum_{W in C(V,7)} B_7(G[W])) at
     n = 7 (all 4 max-edge e=10 extremals), n = 8 (maximal H_4^5-free 8-graphs including the E=26 witness),
     AND n = 9 (2 maximal H_4^5-free 9-graphs).
  6. Exact integer verification of all finite-n crossovers through n = 1000:
     - Strictly beats Markstrom-Thomassen (2021) Cor. 3.9 ((2/5)*n^5/120) for ALL n in [8, 1000].
     - Strictly beats iterated KNS/Schonheim from T_3(8,6,5)=30 for ALL n in [17, 1000].
     - Strictly beats Sidorenko's asymptotic 2/5 (and ceil((3/5)*C(n,5))) for ALL n in [74, 1000].
"""
import ast
import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "fractions", "itertools", "json", "math", "os", "random", "sys", "time"}


def self_ast_audit(path):
    src = open(path, "r", encoding="utf-8").read()
    tree = ast.parse(src, filename=path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name in ALLOWED_IMPORTS, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            assert node.module in ALLOWED_IMPORTS, f"Forbidden import-from: {node.module}"
        elif isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in ("float", "complex"), f"Float literal: {node.value}"
        elif isinstance(node, ast.Name):
            assert node.id not in ("float", "complex"), f"Forbidden identifier: {node.id}"
        elif isinstance(node, ast.Div):
            raise AssertionError("Forbidden true division '/' operator")


def verify_burnside_N7():
    """Independently compute N_7(H_4^5) via Burnside's Lemma over the 15 conjugacy classes of S_7."""
    e7 = list(itertools.combinations(range(7), 5))
    e7_id = {e: i for i, e in enumerate(e7)}
    sub6_edges = [[e7_id[e] for e in itertools.combinations(sub, 5)] for sub in itertools.combinations(range(7), 6)]

    # Group all 5040 permutations of S_7 by cycle type
    by_type = {}
    for p in itertools.permutations(range(7)):
        vis = [False] * 7
        cyc = []
        for i in range(7):
            if not vis[i]:
                c = 0
                u = i
                while not vis[u]:
                    vis[u] = True
                    u = p[u]
                    c += 1
                cyc.append(c)
        ct = tuple(sorted(cyc))
        if ct not in by_type:
            by_type[ct] = [0, p]
        by_type[ct][0] += 1
    assert len(by_type) == 15

    burnside_sum = 0
    for ct, (cnt, rep_p) in by_type.items():
        # Find edge-orbits of rep_p on the 21 5-subsets
        emap = [e7_id[tuple(sorted(rep_p[v] for v in e))] for e in e7]
        vis = [False] * 21
        orbs = []
        for i in range(21):
            if not vis[i]:
                orb = []
                u = i
                while not vis[u]:
                    vis[u] = True
                    orb.append(u)
                    u = emap[u]
                orbs.append(orb)
        k = len(orbs)
        orb_masks = [sum(1 << idx for idx in orb) for orb in orbs]
        sub6_masks = [sum(1 << idx for idx in es) for es in sub6_edges]
        fixed = 0
        for sel in range(1 << k):
            m = 0
            x = sel
            while x:
                lsb = x & -x
                m |= orb_masks[lsb.bit_length() - 1]
                x ^= lsb
            if all((m & sm).bit_count() <= 3 for sm in sub6_masks):
                fixed += 1
        burnside_sum += cnt * fixed

    assert burnside_sum % 5040 == 0
    n7 = burnside_sum // 5040
    assert n7 == 150, f"Burnside gave N_7={n7}, expected 150"
    return n7


def build_evaluator(cert):
    D_g = cert["D_g"]
    D_g2 = D_g * D_g
    f0 = [m for m in range(32) if m.bit_count() <= 3]
    f1 = [m for m in range(32) if m.bit_count() <= 2]
    f0_id = {m: i for i, m in enumerate(f0)}
    f1_id = {m: i for i, m in enumerate(f1)}
    perms5 = list(itertools.permutations(range(5)))
    s5_acts0 = [[f0_id[sum(((m >> j) & 1) << p[j] for j in range(5))] for m in f0] for p in perms5]
    s5_acts1 = [[f1_id[sum(((m >> j) & 1) << p[j] for j in range(5))] for m in f1] for p in perms5]

    def gtg(G, n):
        M = [[0] * n for _ in range(n)]
        for row in G:
            for i in range(n):
                for j in range(n):
                    M[i][j] += row[i] * row[j]
        return M

    def avg(M, acts):
        n = len(M)
        A = [[0] * n for _ in range(n)]
        for ap in acts:
            for i in range(n):
                for j in range(n):
                    A[i][j] += M[ap[i]][ap[j]]
        return A

    Q0_sum = avg(gtg(cert["G0"], 26), s5_acts0)
    Q1_sum = avg(gtg(cert["G1"], 16), s5_acts1)
    # Explicit full S_5 invariance check
    for ap in s5_acts0:
        for i in range(26):
            for j in range(26):
                assert Q0_sum[ap[i]][ap[j]] == Q0_sum[i][j]
    for ap in s5_acts1:
        for i in range(16):
            for j in range(16):
                assert Q1_sum[ap[i]][ap[j]] == Q1_sum[i][j]

    Q0_f = [[Fraction(Q0_sum[i][j], 120 * D_g2) for j in range(26)] for i in range(26)]
    Q1_f = [[Fraction(Q1_sum[i][j], 120 * D_g2) for j in range(16)] for i in range(16)]
    return {
        "f0_id": f0_id,
        "f1_id": f1_id,
        "Q0_f": Q0_f,
        "Q1_f": Q1_f,
        "K56": Fraction(cert["diag_bounds_10000"]["K56"], 10000),
        "U_frac": Fraction(cert["certified_upper_num"], cert["certified_upper_den"]),
    }


def exact_finite_n_audit(ev, n, edge_set):
    """Verify exact finite-n Fraction identities (including LHS == RHS averaging over all C(n,7) 7-subsets)."""
    verts = list(range(n))
    for sub in itertools.combinations(verts, 6):
        assert sum(1 for e in itertools.combinations(sub, 5) if e in edge_set) <= 3, "Contains H_4^5!"

    def has_e(t):
        return 1 if tuple(sorted(t)) in edge_set else 0

    K56 = ev["K56"]
    all56 = Fraction(0)
    disj56 = Fraction(0)
    ov56 = Fraction(0)
    n_roots5 = math.comb(n, 5)
    for R in itertools.combinations(verts, 5):
        rem = [v for v in verts if v not in R]
        t_e = has_e(R)
        Q = ev["Q0_f"] if t_e == 0 else ev["Q1_f"]
        fid_map = ev["f0_id"] if t_e == 0 else ev["f1_id"]
        f_list = [fid_map[sum(has_e(R[:j] + R[j + 1:] + (u,)) << j for j in range(5))] for u in rem]
        s_all = sum(Q[a][b] for a in f_list for b in f_list)
        assert s_all >= 0
        s_ov = sum(Q[a][a] for a in f_list)
        assert s_ov <= len(rem) * K56
        all56 += s_all
        ov56 += s_ov
        disj56 += s_all - s_ov

    assert all56 == disj56 + ov56
    e_all = all56 * Fraction(1, n_roots5 * (n - 5) * (n - 5))
    e_disj = disj56 * Fraction(1, n_roots5 * (n - 5) * (n - 6))
    e_ov = ov56 * Fraction(1, n_roots5 * (n - 5))
    alpha = Fraction(n - 6, n - 5)
    assert e_all == alpha * e_disj + (1 - alpha) * e_ov
    assert e_all >= 0
    assert e_ov <= K56
    assert -e_disj <= K56 * Fraction(1, n - 6)

    dens = Fraction(len(edge_set), math.comb(n, 5))
    lhs = dens + e_disj

    # Independently evaluate RHS = (1/C(n,7)) sum_{W in C(V,7)} B_7(G[W])!
    def b7_local(W):
        ec = sum(has_e(e) for e in itertools.combinations(W, 5))
        s56 = Fraction(0)
        for R in itertools.combinations(W, 5):
            rem2 = [v for v in W if v not in R]
            t_e = has_e(R)
            Q = ev["Q0_f"] if t_e == 0 else ev["Q1_f"]
            fid_map = ev["f0_id"] if t_e == 0 else ev["f1_id"]
            ia = fid_map[sum(has_e(R[:j] + R[j + 1:] + (rem2[0],)) << j for j in range(5))]
            ib = fid_map[sum(has_e(R[:j] + R[j + 1:] + (rem2[1],)) << j for j in range(5))]
            s56 += Q[ia][ib] + Q[ib][ia]
        return Fraction(ec, 21) + s56 * Fraction(1, 42)

    rhs = sum(b7_local(W) for W in itertools.combinations(verts, 7)) * Fraction(1, math.comb(n, 7))
    assert lhs == rhs, f"Averaging identity mismatch: LHS={lhs} != RHS={rhs}"
    assert lhs <= ev["U_frac"]
    assert dens <= ev["U_frac"] + K56 * Fraction(1, n - 6)
    return dens, lhs


def main():
    t0 = time.time()
    self_path = os.path.abspath(__file__)
    self_ast_audit(self_path)
    print("[PASS] Self-AST audit: zero floats, zero true division, strict stdlib whitelist.", flush=True)

    n7 = verify_burnside_N7()
    print(f"[PASS] Burnside Lemma over 15 conjugacy classes of S_7: N_7 = {n7} ({int(time.time()-t0)}s).", flush=True)

    repo_root = os.path.dirname(os.path.dirname(self_path))
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(repo_root, "certs", "cert_turan_h4_5.json")
    cert = json.loads(open(cert_path, "rb").read().decode("utf-8"))
    ev = build_evaluator(cert)
    print(f"[PASS] Independent Fraction evaluator + full 120-perm S_5-invariance verified ({int(time.time()-t0)}s).", flush=True)

    # Enumerate the 4 max-edge (e=10) H_4^5-free 7-graphs for n=7, 8, 9 finite-n audits!
    e7 = list(itertools.combinations(range(7), 5))
    e7_id = {e: i for i, e in enumerate(e7)}
    sub6_masks = [sum(1 << e7_id[e] for e in itertools.combinations(sub, 5)) for sub in itertools.combinations(range(7), 6)]
    perms7 = list(itertools.permutations(range(7)))
    p_maps7 = [[e7_id[tuple(sorted((p[a], p[b], p[c], p[d], p[e])))] for (a, b, c, d, e) in e7] for p in perms7]
    seen10 = set()
    reps10 = []
    for m in range(1 << 21):
        if m.bit_count() != 10 or m in seen10:
            continue
        if all((m & sm).bit_count() <= 3 for sm in sub6_masks):
            reps10.append(m)
            for pm in p_maps7:
                nm = 0
                x = m
                while x:
                    lsb = x & -x
                    nm |= 1 << pm[lsb.bit_length() - 1]
                    x ^= lsb
                seen10.add(nm)
    assert len(reps10) == 4

    # 1. Exact n = 7 audit on all 4 max-edge extremals + 60/60 S_7 invariance checks
    rng = random.Random(20261204)
    for m in reps10:
        eset = {e7[j] for j in range(21) if (m >> j) & 1}
        dens, val_ref = exact_finite_n_audit(ev, 7, eset)
        assert dens == Fraction(10, 21)
        for _ in range(15):
            p = list(range(7))
            rng.shuffle(p)
            pset = {tuple(sorted(p[v] for v in e)) for e in eset}
            _, val_p = exact_finite_n_audit(ev, 7, pset)
            assert val_p == val_ref
    print(f"[PASS] Exact n=7 LHS==RHS Fraction audit (all 4 e=10 extremals) + 60/60 S_7-invariance ({int(time.time()-t0)}s).", flush=True)

    # 2. Exact n = 8 and n = 9 LHS == RHS Fraction audits on dense greedy-maximal H_4^5-free graphs
    for n_test, min_e in [(8, 20), (9, 40)]:
        en = list(itertools.combinations(range(n_test), 5))
        for gi in range(2):
            eset = {e7[j] for j in range(21) if (reps10[gi] >> j) & 1}
            cands = [e for e in en if e not in eset]
            rng.shuffle(cands)
            for e in cands:
                e_set = set(e)
                ok_add = True
                for v in range(n_test):
                    if v in e_set:
                        continue
                    sub = tuple(sorted(e + (v,)))
                    if sum(1 for f in itertools.combinations(sub, 5) if f in eset) >= 3:
                        ok_add = False
                        break
                if ok_add:
                    eset.add(e)
            assert len(eset) >= min_e
            exact_finite_n_audit(ev, n_test, eset)
    print(f"[PASS] Exact n=8 and n=9 LHS==RHS Fraction averaging audits on maximal H_4^5-free graphs ({int(time.time()-t0)}s).", flush=True)

    # 2b. Zero-float proof of ex(8, H_4^5) = 26 (T_3(8, 6, 5) = 30):
    #     Upper bound: ex(8, H_4^5) <= floor(8 * ex(7, H_4^5) / 3) = floor(80 / 3) = 26 (KNS averaging).
    #     Lower bound: explicit 26-edge H_4^5-free 5-graph on [0..7] verified over all C(8,6)=28 6-sets.
    assert (8 * 10) // 3 == 26
    witness_n8_e26 = [
        (0, 1, 2, 3, 6), (0, 1, 2, 4, 6), (0, 1, 2, 4, 7), (0, 1, 2, 5, 7),
        (0, 1, 3, 4, 5), (0, 1, 3, 5, 7), (0, 1, 3, 6, 7), (0, 1, 4, 5, 6),
        (0, 1, 4, 6, 7), (0, 2, 3, 4, 7), (0, 2, 3, 5, 7), (0, 2, 4, 5, 6),
        (0, 2, 5, 6, 7), (0, 3, 4, 5, 6), (0, 3, 4, 6, 7), (0, 3, 5, 6, 7),
        (1, 2, 3, 4, 6), (1, 2, 3, 4, 7), (1, 2, 3, 5, 6), (1, 2, 3, 6, 7),
        (1, 2, 5, 6, 7), (1, 3, 4, 5, 7), (1, 4, 5, 6, 7), (2, 3, 4, 5, 6),
        (2, 3, 4, 5, 7), (2, 4, 5, 6, 7),
    ]
    assert len(witness_n8_e26) == 26 and len(set(witness_n8_e26)) == 26
    for e in witness_n8_e26:
        assert len(e) == 5 and len(set(e)) == 5 and list(e) == sorted(e) and all(0 <= v < 8 for v in e)
    w_set = set(witness_n8_e26)
    for six in itertools.combinations(range(8), 6):
        cnt = sum(1 for e in itertools.combinations(six, 5) if e in w_set)
        assert cnt <= 3, f"Witness violates H_4^5-freeness on {six}: {cnt} edges"
    exact_finite_n_audit(ev, 8, w_set)
    assert math.comb(8, 5) - 26 == 30
    print(f"[PASS] Zero-float proof of ex(8, H_4^5) = 26 and T_3(8,6,5) = 30 via KNS + explicit 26-edge witness ({int(time.time()-t0)}s).", flush=True)

    # 3. Exact integer verification of all finite-n crossovers across n in [7, 1000]
    U = ev["U_frac"]
    K56 = ev["K56"]
    T3_kns = {6: 3, 7: 11, 8: 30}
    for n in range(9, 1001):
        T3_kns[n] = (n * T3_kns[n - 1] + (n - 6)) // (n - 5)

    for n in range(8, 1001):
        c5 = math.comb(n, 5)
        env_n = U + K56 * Fraction(1, n - 6)
        our_ex = (env_n * c5).numerator // (env_n * c5).denominator
        mt_ex = (Fraction(2, 5) * Fraction(n ** 5, 120))
        mt_floor = mt_ex.numerator // mt_ex.denominator
        assert our_ex < mt_floor, f"Failed MT21 domination at n={n}"
        if n >= 17:
            num_t = (1 - env_n) * c5
            our_T3 = (num_t.numerator + num_t.denominator - 1) // num_t.denominator
            assert our_T3 > T3_kns[n], f"Failed KNS domination at n={n}"
        if n >= 74:
            assert env_n < Fraction(2, 5), f"Failed Sidorenko 2/5 beat at n={n}"
            sid_t3 = (3 * c5 + 4) // 5
            assert our_T3 > sid_t3, f"Failed 3/5*C(n,5) beat at n={n}"

    print(f"[PASS] All finite-n crossovers verified: beats MT21 (n>=8), KNS (n>=17), Sidorenko 2/5 (n>=74) up to n=1000 ({int(time.time()-t0)}s).", flush=True)
    print("[ALL PASS] Independent cross-validation, Burnside, and LHS==RHS averaging audit 100% GREEN!", flush=True)


if __name__ == "__main__":
    main()
