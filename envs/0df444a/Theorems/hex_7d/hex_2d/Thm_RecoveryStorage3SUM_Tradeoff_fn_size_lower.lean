-- Prove2me | Theorems.hex_7d.hex_2d.Thm_RecoveryStorage3SUM_Tradeoff_fn_size_lower
-- name    : RecoveryStorage3SUM.Tradeoff.fn_size_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:50:13.079169+00:00
-- url     : https://prove2.me/theorems/7d2d69bd-314e-5f52-b50d-a8c170e278bb
-- title:
--   Section 5.1, lower bound: $\sqrt{(2p)^3q/T}\ge 2p/\sqrt T$ when $q\ge 1/(2p)$
-- statement:
--   A lower bound for the Fiat–Naor size expression of Section 5.1 (pp.13–14).
--
--   Let $p>0$ and $T>0$, and let $q$ be a collision probability with $q\ge1/(2p)$. Then
--
--   $$\frac{2p}{\sqrt T}\ \le\ \sqrt{\frac{(2p)^3\,q}{T}} .$$
--
--   By Lemma 2.3, the FN structure built for the padded self-map $G^{(k)}_i:[2p]\to[2p]$ has size $\tilde O(\sqrt{N^3q/T})$, with $N=2p$ and $q=q(G^{(k)}_i)$. Section 5.1 combines this with Claim 4.2 to get $S_i=\tilde O(\sqrt{p\sum_rd_{i,r}^2/T}+p/\sqrt T)$. Every self-map of $[2p]$ has $q\ge1/(2p)$, by Cauchy–Schwarz over the $2p$ values. This statement then shows that the size expression is always at least $2p/\sqrt T$. So the second term $p/\sqrt T$ of $S_i$, and the resulting $\tilde O(Lp/\sqrt T)=\tilde O(n^2/\sqrt T)$ in the total space, cannot be avoided within this analysis.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('By Lemma 2.3 and Claim 4.2, the structure for G_i has size S_i = O~(sqrt(p sum_r d_{i,r}^2 / T) + p/sqrt T)'), pp.13-14, with Lemma 2.3 (size O~(sqrt(N^3 q(f)/T))), p.6; matching lower bound on the second term

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lower-bound counterpart of the per-structure size bound of Section 5.1, p.13–14: the
Fiat–Naor size expression `√(N³ q / T)` with `N = 2p` is at least `2p / √T` whenever the
collision probability satisfies `q ≥ 1/(2p)`, which holds for every self-map of `[2p]`. So the
`p / √T` term of `S_i = Õ(√(p ∑_r d_{i,r}² / T) + p / √T)`, and with it the `Lp / √T` term of the
total space, cannot be removed within this analysis. -/
theorem fn_size_lower (p T q : ℝ) (hp : 0 < p) (hT : 0 < T) (hq : 1 / (2 * p) ≤ q) :
    2 * p / Real.sqrt T ≤ Real.sqrt ((2 * p) ^ 3 * q / T) := by sorry

end RecoveryStorage3SUM.Tradeoff
