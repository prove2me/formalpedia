-- Prove2me | Theorems.hex_61.hex_76.Thm_LeastSquares_convex_comb_mem_l1PredictorClass
-- name    : LeastSquares.convex_comb_mem_l1PredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:34.67215+00:00
-- url     : https://prove2.me/theorems/6176c60c-8edd-5d98-9610-6d07a013be1f
-- title:
--   Least Squares: convex comb mem l1 Predictor Class
-- statement:
--   Convex combination stays in l1PredictorClass
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L167-L189
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L167-L189

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.convex_comb_mem_l1PredictorClass {f g : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} {t : ℝ}
    (hf : f ∈ l1PredictorClass d R) (hg : g ∈ l1PredictorClass d R)
    (ht_pos : 0 ≤ t) (ht_le : t ≤ 1) :
    t • f + (1 - t) • g ∈ l1PredictorClass d R := by sorry
