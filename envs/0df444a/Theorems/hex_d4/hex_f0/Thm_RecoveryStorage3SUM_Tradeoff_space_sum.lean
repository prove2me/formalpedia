-- Prove2me | Theorems.hex_d4.hex_f0.Thm_RecoveryStorage3SUM_Tradeoff_space_sum
-- name    : RecoveryStorage3SUM.Tradeoff.space_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:48:49.415509+00:00
-- url     : https://prove2.me/theorems/d4f02aff-ce5c-59cf-b800-2871700e187e
-- title:
--   Total size of the Fiat–Naor structures (Cauchy–Schwarz step)
-- statement:
--   Section 5.1, space complexity.
--
--   Let $L\ge0$ be an integer, let $p\ge0$ and $T>0$ be reals, and let $D_1,\dots,D_L\ge0$; here $D_i=\sum_r d_{i,r}^2$ is the sum of squared loads of part $i$. The Fiat–Naor structure for part $i$ has size $S_i=\sqrt{pD_i/T}+p/\sqrt T$ up to polylogarithmic factors, and
--   $$\sum_{i=1}^{L}\Bigl(\sqrt{\frac{pD_i}{T}}+\frac{p}{\sqrt T}\Bigr)\le\sqrt{\frac{Lp\sum_i D_i}{T}}+\frac{Lp}{\sqrt T}.$$
--
--   This is the Cauchy–Schwarz step $\sum_{i\le L}\sqrt{x_i}\le\sqrt{L\sum_i x_i}$ of the space analysis. Combined with the load check $\sum_{i,r}d_{i,r}^2\le2n^2\log^2n$ and $Lp=\widetilde O(n^2)$, it gives total space $\widetilde O(n^2/\sqrt T)=\widetilde O(n^{2-t/2})$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1 (The time-space tradeoff), pp.13-14

import Mathlib

set_option autoImplicit false

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14: summing the Fiat–Naor structure sizes
`S_i = √(p ∑_r d_{i,r}² / T) + p / √T` over `i ∈ [L]` and applying Cauchy–Schwarz
`∑_{i ≤ L} √x_i ≤ √(L ∑ x_i)`. -/
theorem space_sum (L : ℕ) (p T : ℝ) (hp : 0 ≤ p) (hT : 0 < T) (D : Fin L → ℝ)
    (hD : ∀ i, 0 ≤ D i) :
    ∑ i, (Real.sqrt (p * D i / T) + p / Real.sqrt T) ≤
      Real.sqrt (L * p * (∑ i, D i) / T) + L * p / Real.sqrt T := by sorry

end RecoveryStorage3SUM.Tradeoff
