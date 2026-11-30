-- Prove2me | Theorems.hex_90.hex_5b.Thm_intermediate_integral_bound
-- name    : intermediate_integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:16.663742+00:00
-- url     : https://prove2.me/theorems/905b10d6-22f3-56b5-b1cf-86b1d7acfdaf
-- title:
--   intermediate integral bound: intermediate integral bound
-- statement:
--   (1/√n) δ * ∫₀^1 √(d * log(1+2/u)) du ≤ 2δ√(d/n)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L436-L480
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L436-L480

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem intermediate_integral_bound
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)⁻¹.sqrt * (δ * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 / u))) ≤
    2 * δ * Real.sqrt ((d : ℝ) / n) := by sorry
