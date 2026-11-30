-- Prove2me | Theorems.hex_a2.hex_3a.Thm_one_plus_two_div_le_three_div
-- name    : one_plus_two_div_le_three_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:54.376227+00:00
-- url     : https://prove2.me/theorems/a23aec53-11b8-53fe-947d-9447c0e26810
-- title:
--   one plus two div le three div: one plus two div le three div
-- statement:
--   Upper bound: 1 + 2/u ≤ 3/u for u ∈ (0, 1]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L26-L34
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L26-L34

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem one_plus_two_div_le_three_div {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 + 2 / u ≤ 3 / u := by sorry
