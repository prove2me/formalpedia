-- Prove2me | Theorems.hex_6b.hex_5f.Thm_RecoveryStorage3SUM_Tradeoff_fn_size_part
-- name    : RecoveryStorage3SUM.Tradeoff.fn_size_part
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:32:49.451515+00:00
-- url     : https://prove2.me/theorems/6b5f9e69-fa2b-5ecd-a13d-7da387dd4c65
-- title:
--   Section 5.1: FN structure size $\sqrt{(2p)^3q/T}\le 2\sqrt{pD/T}+3p/\sqrt T$
-- statement:
--   Size of one FN structure, Section 5.1 (space complexity), pp.13–14.
--
--   Fix a part $i$ and a partition, and let $G=G^{(k)}_i:[2p]\to[2p]$ be the padded map, so $N=2p$. Lemma 2.3 (Fiat–Naor) gives a structure of size $\widetilde O\bigl(\sqrt{N^3q(G)/T}\bigr)$, and Claim 4.2 gives $q(G)\le\frac1p+\frac{D}{4p^2}$ with $D=\sum_{r\in[p]}d_{i,r}^2$. Let $p,T>0$, $D\ge0$, and $0\le q\le\frac1p+\frac{D}{4p^2}$. Then
--
--   $$\sqrt{\frac{(2p)^3\,q}{T}}\le2\sqrt{\frac{pD}{T}}+\frac{3p}{\sqrt T}.$$
--
--   Thus $S_i=\widetilde O\bigl(\sqrt{p\sum_r d_{i,r}^2/T}+p/\sqrt T\bigr)$, which is the per-structure size summed in the space analysis via Cauchy–Schwarz.
--
--   **Formalization Note** $q$ stands for the collision probability $q(G)$; the square root is `Real.sqrt`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 (space complexity, S_i via Lemma 2.3 and Claim 4.2), pp.13-14; Lemma 2.3, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.13–14: by Lemma 2.3 the FN structure for the padded map `G_i : [2p] → [2p]` has
size `Õ(√(N³ q(G_i)/T))` with `N = 2p`, and by Claim 4.2 `q(G_i) ≤ 1/p + D/(4p²)` with
`D = ∑_r d_{i,r}²`; hence `√((2p)³ q / T) ≤ 2 √(p D / T) + 3 p / √T`, i.e.
`S_i = Õ(√(p ∑_r d_{i,r}² / T) + p / √T)`. -/
theorem fn_size_part (p T D q : ℝ) (hp : 0 < p) (hT : 0 < T) (hD : 0 ≤ D) (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / p + D / (4 * p ^ 2)) :
    Real.sqrt ((2 * p) ^ 3 * q / T) ≤ 2 * Real.sqrt (p * D / T) + 3 * p / Real.sqrt T := by sorry

end RecoveryStorage3SUM.Tradeoff
