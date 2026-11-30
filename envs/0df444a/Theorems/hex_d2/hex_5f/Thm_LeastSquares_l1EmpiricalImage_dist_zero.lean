-- Prove2me | Theorems.hex_d2.hex_5f.Thm_LeastSquares_l1EmpiricalImage_dist_zero
-- name    : LeastSquares.l1EmpiricalImage_dist_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:31.264284+00:00
-- url     : https://prove2.me/theorems/d25f9072-9e14-5a81-a266-af02234b0e66
-- title:
--   Least Squares: l1 Empirical Image dist zero
-- statement:
--   Distance from 0 in EmpiricalSpace equals empirical norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L139-L149
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L139-L149

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1EmpiricalImage_dist_zero (x : Fin n → EuclideanSpace ℝ (Fin d))
    (h : (EuclideanSpace ℝ (Fin d)) → ℝ) :
    dist (l1EmpiricalImage x h) (0 : EmpiricalSpace n) = empiricalNorm n (fun i => h (x i)) := by sorry
