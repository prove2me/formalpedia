-- Prove2me | Theorems.hex_79.hex_3f.Thm_LeastSquares_euclideanToEmpirical_apply
-- name    : LeastSquares.euclideanToEmpirical_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:26.607192+00:00
-- url     : https://prove2.me/theorems/793f044e-b0dd-5205-9027-509f46db657c
-- title:
--   Least Squares: euclidean To Empirical apply
-- statement:
--   The Least Squares construction uses the euclidean To Empirical apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L66-L67
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean#L66-L67

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.euclideanToEmpirical_apply (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanToEmpirical n v i = v i := by sorry
