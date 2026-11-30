-- Prove2me | Theorems.hex_99.hex_0b.Thm_LeastSquares_l1LocalizedBallImage_subset
-- name    : LeastSquares.l1LocalizedBallImage_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:56:14.326542+00:00
-- url     : https://prove2.me/theorems/990bf831-6ff2-5d07-8d9a-59452581c72d
-- title:
--   Least Squares: l1 Localized Ball Image subset
-- statement:
--   The image of B_n(δ) in EmpiricalSpace is contained in the ball of radius δ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L152-L158
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean#L152-L158

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1LocalizedBallImage_subset {d : ℕ} {R δ : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} :
    l1EmpiricalImage x '' (l1LocalizedBall d R δ θ_star x) ⊆
    Metric.closedBall (0 : EmpiricalSpace n) δ := by sorry
