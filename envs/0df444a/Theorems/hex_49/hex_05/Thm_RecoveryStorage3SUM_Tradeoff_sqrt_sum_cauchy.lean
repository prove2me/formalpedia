-- Prove2me | Theorems.hex_49.hex_05.Thm_RecoveryStorage3SUM_Tradeoff_sqrt_sum_cauchy
-- name    : RecoveryStorage3SUM.Tradeoff.sqrt_sum_cauchy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:30.224982+00:00
-- url     : https://prove2.me/theorems/4905ca95-acf1-5e20-9262-f4efa1a3daad
-- title:
--   Section 5.1: $\sum_{i<L}\sqrt{x_i}\le\sqrt{L\sum_i x_i}$
-- statement:
--   The Cauchy–Schwarz step of the space bound, from Section 5.1, p.14.
--
--   Let $L\in\mathbb N$ and let $x_0,\dots,x_{L-1}$ be nonnegative reals. Then
--
--   $$\sum_{i<L}\sqrt{x_i}\le\sqrt{L\sum_{i<L}x_i}.$$
--
--   In the space analysis, $x_i=p\sum_rd_{i,r}^2/T$ and $\sqrt{x_i}$ is, up to logarithmic factors, the size of the FN structure for $G_i$ (Lemma 2.3 and Claim 4.2). The inequality bounds their total size over the $L$ parts by $\sqrt{Lp\sum_{i,r}d_{i,r}^2/T}$. The load check $\sum_{i,r}d_{i,r}^2\le2n^2\log^2n$ and $Lp=\tilde O(n^2)$ then give $\tilde O(n^2/\sqrt T)$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('furthermore, we have the inequality sum_{i<=L} sqrt(x_i) <= sqrt(L sum_i x_i) (following Cauchy–Schwarz)'), p.14

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.1, p.14 ("we have the inequality `∑_{i ≤ L} √x_i ≤ √(L ∑_i x_i)` (following
Cauchy–Schwarz)"): for nonnegative reals `x_0, …, x_{L-1}`,
`∑_i √x_i ≤ √(L · ∑_i x_i)`. -/
theorem sqrt_sum_cauchy (L : ℕ) (x : Fin L → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, Real.sqrt (x i) ≤ Real.sqrt (L * ∑ i, x i) := by sorry

end RecoveryStorage3SUM.Tradeoff
