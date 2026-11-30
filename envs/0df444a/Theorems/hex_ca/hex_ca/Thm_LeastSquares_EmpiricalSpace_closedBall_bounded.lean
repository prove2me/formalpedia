-- Prove2me | Theorems.hex_ca.hex_ca.Thm_LeastSquares_EmpiricalSpace_closedBall_bounded
-- name    : LeastSquares.EmpiricalSpace_closedBall_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:57:07.717565+00:00
-- url     : https://prove2.me/theorems/caca738d-f10f-5a4a-bd84-4a28dd04902e
-- title:
--   Least Squares: Empirical Space closed Ball bounded
-- statement:
--   The closed ball in EmpiricalSpace is bounded
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L1059-L1061
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean#L1059-L1061

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.EmpiricalSpace_closedBall_bounded (n : ℕ) (r : ℝ) :
    Bornology.IsBounded (Metric.closedBall (0 : EmpiricalSpace n) r) := by sorry
