-- Prove2me | Theorems.hex_7e.hex_8d.Thm_Helfgott_sum_window_sqrt_book
-- name    : Helfgott.sum_window_sqrt_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:14:11.943326+00:00
-- url     : https://prove2.me/theorems/7e8d1fac-d9e8-5062-b86a-74ac4d3dd1a7
-- title:
--   Window sums bounded by square roots of L2 masses
-- statement:
--   Let $S$ be weights $m\ge0$ on complex points with $|\Im u|\le T_0$, $h>0$, $T_0\ge0$, $J\in\mathbb N$, $T_0<Jh$, each window carrying weight at most $Z\ge0$. Let $f$ be differentiable with continuous derivative $f'$, $\int|f|^2\le A$, $\int|f'|^2\le B$ with $A,B>0$. Then $\sum_{S} m\,|f(\Im u)|\le Z\big(\frac1h\sqrt{A\cdot 2Jh}+\sqrt{B\cdot 2Jh}\big)$.
-- source:
--   TernaryGoldbach.Explicit.LineZeros.sum_window_fline_le (generic form)

import Mathlib
import Theorems.hex_ed.hex_20.Thm_Helfgott_norm_le_sobolev_book
import Theorems.hex_af.hex_e6.Thm_Helfgott_sum_window_le_book
import Theorems.hex_25.hex_15.Thm_Helfgott_intervalIntegral_norm_le_sqrt_book
open Complex MeasureTheory Set Filter
open scoped Real

namespace Helfgott

theorem sum_window_sqrt_book {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ}
    (hh : 0 < h) (hT0 : 0 ≤ T0) (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hintf : Integrable fun t => ‖f t‖ ^ 2) (hintf' : Integrable fun t => ‖f' t‖ ^ 2)
    (hfA : ∫ t, ‖f t‖ ^ 2 ≤ A) (hfB : ∫ t, ‖f' t‖ ^ 2 ≤ B) :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤ Z * ((1 / h) * √(A * (2 * (J * h))) + √(B * (2 * (J * h)))) := by sorry

end Helfgott
