-- Prove2me | Theorems.hex_8b.hex_2f.Thm_LeastSquares_designMatrixMul_apply_sum_columns
-- name    : LeastSquares.designMatrixMul_apply_sum_columns
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:50:06.601426+00:00
-- url     : https://prove2.me/theorems/8b2f0095-5d21-5877-a163-da2f4b438133
-- title:
--   Least Squares: design Matrix Mul apply sum columns
-- statement:
--   Design matrix applied to θ at index i can be expressed using columns
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L63-L71
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean#L63-L71

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixMul_apply_sum_columns (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    (designMatrixMul x θ) i = ∑ j, θ j * (designMatrixColumn x j) i := by sorry
