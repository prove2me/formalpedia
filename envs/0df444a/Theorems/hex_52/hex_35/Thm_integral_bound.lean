-- Prove2me | Theorems.hex_52.hex_35.Thm_integral_bound
-- name    : integral_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:34:02.133354+00:00
-- url     : https://prove2.me/theorems/52355197-3dcf-5205-8418-bd06eef867a3
-- title:
--   integral bound: integral bound
-- statement:
--   The main integral bound: (1/√n) ∫₀^δ √(d * log(1+2δ/s)) ds ≤ 2δ√(d/n).
--
--   This follows from the change of variables s = δu, giving:
--     ∫₀^δ √(d * log(1+2δ/s)) ds = δ ∫₀^1 √(d * log(1+2δ/(δu))) du = δ ∫₀^1 √(d * log(1+2/u)) du
--   Then `intermediate_integral_bound` provides the final bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L487-L509
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L487-L509

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integral_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)⁻¹.sqrt * ∫ s in (0 : ℝ)..δ, Real.sqrt (d * Real.log (1 + 2 * δ / s)) ≤
    2 * δ * Real.sqrt ((d : ℝ) / n) := by sorry
