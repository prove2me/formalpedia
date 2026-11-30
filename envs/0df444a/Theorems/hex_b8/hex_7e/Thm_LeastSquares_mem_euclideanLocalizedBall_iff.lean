-- Prove2me | Theorems.hex_b8.hex_7e.Thm_LeastSquares_mem_euclideanLocalizedBall_iff
-- name    : LeastSquares.mem_euclideanLocalizedBall_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:57:23.768619+00:00
-- url     : https://prove2.me/theorems/b87ea473-b762-58ae-8d8f-8e33369e79b7
-- title:
--   Least Squares: mem euclidean Localized Ball iff
-- statement:
--   Membership in Euclidean localized ball via parameter θ
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L126-L136
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L126-L136

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_euclideanLocalizedBall_iff (_hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (δ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ euclideanLocalizedBall n d δ x ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), v = designMatrixMul x θ ∧ ‖v‖ ≤ δ * Real.sqrt n := by sorry
