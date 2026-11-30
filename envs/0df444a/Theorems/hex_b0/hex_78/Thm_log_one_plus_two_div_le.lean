-- Prove2me | Theorems.hex_b0.hex_78.Thm_log_one_plus_two_div_le
-- name    : log_one_plus_two_div_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:59:45.732696+00:00
-- url     : https://prove2.me/theorems/b078b5be-de93-5eee-a222-680485b45fe2
-- title:
--   log one plus two div le: log one plus two div le
-- statement:
--   log(1 + 2/u) ≤ log 3 + log(1/u) for u ∈ (0, 1]
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L37-L48
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L37-L48

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem log_one_plus_two_div_le {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.log (1 + 2 / u) ≤ Real.log 3 + Real.log (1 / u) := by sorry
