-- Prove2me | Theorems.hex_96.hex_2a.Thm_LeastSquares_designMatrixMul_mem_range
-- name    : LeastSquares.designMatrixMul_mem_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:27.020744+00:00
-- url     : https://prove2.me/theorems/962a25bd-8ff5-5889-87f9-17766a33068a
-- title:
--   Least Squares: design Matrix Mul mem range
-- statement:
--   The design matrix induces an isometry from ℝ^d to its range when properly normalized.
--       More precisely, if we consider the range with the induced Euclidean norm,
--       then the map preserves the norm structure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L378-L382
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L378-L382

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.designMatrixMul_mem_range (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x θ ∈ designMatrixRange n d x := by sorry
