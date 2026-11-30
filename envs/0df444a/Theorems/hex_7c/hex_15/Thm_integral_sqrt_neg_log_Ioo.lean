-- Prove2me | Theorems.hex_7c.hex_15.Thm_integral_sqrt_neg_log_Ioo
-- name    : integral_sqrt_neg_log_Ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:14.034645+00:00
-- url     : https://prove2.me/theorems/7c151ce1-4cac-56ca-a805-7f4c91ff5685
-- title:
--   integral sqrt neg log Ioo: integral sqrt neg log Ioo
-- statement:
--   The integral ∫_{Ioo 0 1} √(-log u) du = √π/2.
--   This follows from the substitution t = -log u via change of variables.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L150-L198
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L150-L198

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integral_sqrt_neg_log_Ioo :
    ∫ u in Set.Ioo (0 : ℝ) 1, Real.sqrt (-Real.log u) =
    Real.sqrt Real.pi / 2 := by sorry
