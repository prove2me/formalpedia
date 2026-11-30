-- Prove2me | Theorems.hex_91.hex_82.Thm_integral_sqrt_eq_integral_rpow
-- name    : integral_sqrt_eq_integral_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:13.934046+00:00
-- url     : https://prove2.me/theorems/9182405e-6328-59e1-af87-14dc65e37d34
-- title:
--   integral sqrt eq integral rpow: integral sqrt eq integral rpow
-- statement:
--   Integral equivalence: ∫ √t * e^(-t) dt = ∫ t^(1/2) * e^(-t) dt
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L135-L140
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L135-L140

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integral_sqrt_eq_integral_rpow :
    ∫ t in Set.Ioi (0 : ℝ), Real.sqrt t * Real.exp (-t) =
    ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ)⁻¹) * Real.exp (-t) := by sorry
