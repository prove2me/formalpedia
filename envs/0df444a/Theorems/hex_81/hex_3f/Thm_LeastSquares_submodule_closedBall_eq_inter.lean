-- Prove2me | Theorems.hex_81.hex_3f.Thm_LeastSquares_submodule_closedBall_eq_inter
-- name    : LeastSquares.submodule_closedBall_eq_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:55:39.592336+00:00
-- url     : https://prove2.me/theorems/813fa782-7d47-5b1c-aabe-52133abc08ca
-- title:
--   Least Squares: submodule closed Ball eq inter
-- statement:
--   The ball in a subspace V equals the intersection of the ambient ball with V
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L417-L438
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L417-L438

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.submodule_closedBall_eq_inter (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    V.subtypeL '' (Metric.closedBall (0 : V) r) =
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩ V := by sorry
