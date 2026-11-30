-- Prove2me | Theorems.hex_78.hex_8f.Thm_RecoveryStorage3SUM_Tradeoff_sqrt_sum_equality
-- name    : RecoveryStorage3SUM.Tradeoff.sqrt_sum_equality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:36.558967+00:00
-- url     : https://prove2.me/theorems/788fca61-a119-5da6-ab86-5e3af62ebc55
-- title:
--   Section 5.1, sharpness: $\sum_i\sqrt{x_i}=\sqrt{L\sum_i x_i}$ iff all $x_i$ equal
-- statement:
--   The equality case of the Cauchy–Schwarz step in the space analysis of Section 5.1 (p.14).
--
--   Let $L\ge0$ and let $x_0,\dots,x_{L-1}$ be nonnegative reals. Section 5.1 uses the inequality $\sum_{i<L}\sqrt{x_i}\le\sqrt{L\sum_ix_i}$. Equality holds exactly when the $x_i$ are all equal:
--
--   $$\sum_{i<L}\sqrt{x_i}=\sqrt{L\sum_{i<L}x_i}\iff x_i=x_j\ \text{ for all } i,j<L .$$
--
--   In the paper, $x_i$ is, up to factors depending only on $p$ and $T$, the quantity $\sum_r d_{i,r}^2$ that controls the size $S_i$ of the FN structure of part $i$. The inequality bounds the total space $\sum_iS_i$ by that of a single structure over the aggregate load. This statement shows the bound is attained precisely when all parts carry the same load, so aggregating the loads loses nothing in the balanced case.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.1 ('we have the inequality sum_{i<=L} sqrt(x_i) <= sqrt(L sum_i x_i) (following Cauchy-Schwarz)'), p.14; equality case

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Sharpness of the Cauchy–Schwarz step of Section 5.1, p.14 (`∑_{i ≤ L} √x_i ≤ √(L ∑_i x_i)`):
for nonnegative reals `x_0, …, x_{L-1}`, equality holds if and only if all `x_i` are equal. So
the bound on the total FN space `∑_i S_i` is tight exactly when the parts' loads are balanced. -/
theorem sqrt_sum_equality (L : ℕ) (x : Fin L → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, Real.sqrt (x i) = Real.sqrt (L * ∑ i, x i) ↔ ∀ i j, x i = x j := by sorry

end RecoveryStorage3SUM.Tradeoff
