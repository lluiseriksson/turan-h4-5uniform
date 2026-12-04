# Breaking Sidorenko's 44-Year $2/5$ Barrier for $\pi(H_4^5)$ and 3-Fold Covering Designs $C_3(n, n-5, n-6)$

**Author:** Lluis Eriksson (`Independent Researcher, Östersund, Sweden`, `editor@airr.science`)  
**License:** MIT  

## Main Result

We establish the first strict improvement in 44 years over Sidorenko's (1982, Eq. 7) upper bound $\pi(H_4^5) \le 2/5 = 0.4000$ (confirmed as the standing upper bound in Sidorenko 2024 *JCTB* 169 and Pikhurko–Yang–Zhu Oct 2026 `arXiv:2610.11757v2` Eq. 1.1) on the 5-uniform hypergraph $H_4^5$ ($6$ vertices, $4$ edges):

$$\pi\!\left(H_4^5\right) \le \frac{9{,}744{,}221}{25{,}000{,}000} = 0.38976884 < \frac{39}{100} < \frac{2}{5}$$

Equivalently, the asymptotic 3-fold covering design density $t_3(6,5) = 1 - \pi(H_4^5)$ satisfies:

$$t_3(6,5) := \lim_{n \to \infty} \frac{C_3(n, n-5, n-6)}{\binom{n}{5}} \ge \frac{15{,}255{,}779}{25{,}000{,}000} = 0.61023116 > \frac{61}{100} > \frac{3}{5}$$

### Single-Term Finite-$n$ Envelope and Unconditional All-$n$ Domination

Because the certified $(3,5)$ block vanishes identically ($K_{35} = 0$), every $H_4^5$-free 5-graph $G$ on $n \ge 7$ vertices satisfies the single-term envelope:

$$\frac{|E(G)|}{\binom{n}{5}} \le \frac{9{,}744{,}221}{25{,}000{,}000} + \frac{6{,}947}{10{,}000\,(n - 6)}$$

- Strictly beats Markström–Thomassen's (2021, *J. Combin.* 12, Cor. 3.9) finite-$n$ bound $\lfloor n^5/300 \rfloor$ for **every integer $n \ge 8$** (formally proved in Lean 4.31.0).
- Strictly beats the iterated Katona–Nemetz–Simonovits / Schönheim recurrence initialized from $T_3(8,6,5) = 30$ for **every integer $n \ge 17$** (formally proved in Lean 4.31.0).
- Strictly beats Sidorenko's asymptotic $2/5$ (and $\lceil \frac{3}{5}\binom{n}{5}\rceil$) at finite $n$ for **every integer $n \ge 74$** (formally proved in Lean 4.31.0).

## Artifacts and Verification

- `certs/cert_turan_h4_5.json` (`1,253 B`, `SHA-256 = 7810ea395a1a2799c86100608cbe8768285a14e368f756c7648960bd028efd9d`): Exact zero-float integer Cholesky certificate ($F_0 \in \mathbb{Z}^{6\times 26}$, $F_1 \in \mathbb{Z}^{4\times 16}$, common denominator $7!\cdot 10^8 = 504{,}000{,}000{,}000$).
- `verify/verify_zero_float.py` (`~1s`): AST-audited, zero-float pure-stdlib exhaustive verifier scanning all $2^{21}$ 7-graphs ($236{,}926$ labeled $H_4^5$-free 7-graphs, $150$ $S_7$-orbits), reconstructing $S_5$-averaged Gram matrices, and certifying $\max B_7 = 9{,}744{,}221/25{,}000{,}000$.
- `verify/verify_cross_and_invariance.py` (`~4s`): Independent AST-audited verifier checking Burnside's Lemma ($N_7 = 150$), full 120-permutation $S_5$-invariance, exact `Fraction` finite-$n$ averaging (`LHS == RHS`) at $n = 7, 8, 9$, `60/60` $S_7$-invariance, and all finite-$n$ crossovers through $n = 1000$.
- `lean/TuranH4FiveUniform/`: Zero-dependency Lean 4.31.0 formalization (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only).

## Reproducing All Checks

```bash
python3 -u verify/verify_zero_float.py certs/cert_turan_h4_5.json
python3 -u verify/verify_cross_and_invariance.py certs/cert_turan_h4_5.json
cd lean && lake build
```
