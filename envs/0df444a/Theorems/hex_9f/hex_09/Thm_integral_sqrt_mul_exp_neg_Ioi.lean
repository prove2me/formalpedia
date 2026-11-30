-- Prove2me | Theorems.hex_9f.hex_09.Thm_integral_sqrt_mul_exp_neg_Ioi
-- name    : integral_sqrt_mul_exp_neg_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:09.174748+00:00
-- url     : https://prove2.me/theorems/9f0990a2-7c5e-5023-b67f-d8ce1ccb58a5
-- title:
--   integral sqrt mul exp neg Ioi: integral sqrt mul exp neg Ioi
-- statement:
--   The integral ∫_{Ioi 0} √t * e^{-t} dt equals √π/2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L143-L146
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L143-L146

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integral_sqrt_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) = Real.sqrt Real.pi / 2 := by sorry
