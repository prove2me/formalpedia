-- Prove2me | Theorems.hex_9e.hex_e4.Thm_integrableOn_sqrt_d_times_bound
-- name    : integrableOn_sqrt_d_times_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:02:55.810927+00:00
-- url     : https://prove2.me/theorems/9ee48e6e-edc5-5117-8405-af3bd88cdec9
-- title:
--   integrable On sqrt d times bound: integrable On sqrt d times bound
-- statement:
--   Integrability of √d * (√(log 3) + √(-log u)) on (0,1)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L247-L262
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean#L247-L262

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal

theorem integrableOn_sqrt_d_times_bound (d : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u => Real.sqrt d * (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)))
      (Set.Ioo (0 : ℝ) 1) volume := by sorry
