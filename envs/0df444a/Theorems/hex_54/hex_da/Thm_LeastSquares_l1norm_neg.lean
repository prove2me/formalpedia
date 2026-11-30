-- Prove2me | Theorems.hex_54.hex_da.Thm_LeastSquares_l1norm_neg
-- name    : LeastSquares.l1norm_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:05.347176+00:00
-- url     : https://prove2.me/theorems/54da8ed9-4093-5670-8eda-8a472eb8a8e8
-- title:
--   Least Squares: l1norm neg
-- statement:
--   ℓ₁ norm of negation equals ℓ₁ norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L134-L138
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L134-L138

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1norm_neg (θ : EuclideanSpace ℝ (Fin d)) : l1norm (-θ) = l1norm θ := by sorry
