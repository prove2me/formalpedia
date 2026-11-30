-- Prove2me | Theorems.hex_ce.hex_f6.Thm_log_one_plus_two_delta_div_eps_bound
-- name    : log_one_plus_two_delta_div_eps_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:04:38.532653+00:00
-- url     : https://prove2.me/theorems/cef65df6-d818-50dd-bd16-23ac24ae5eaa
-- title:
--   log one plus two delta div eps bound: log one plus two delta div eps bound
-- statement:
--   log(1 + 2δ/ε) ≤ log(1 + 2δ) - log(ε) for ε ∈ (0, 1)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L93-L105
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L93-L105

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem log_one_plus_two_delta_div_eps_bound {δ ε : ℝ} (hδ : 0 < δ)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    Real.log (1 + 2 * δ / ε) ≤ Real.log (1 + 2 * δ) - Real.log ε := by sorry
