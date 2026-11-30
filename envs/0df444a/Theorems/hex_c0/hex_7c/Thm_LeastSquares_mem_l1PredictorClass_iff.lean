-- Prove2me | Theorems.hex_c0.hex_7c.Thm_LeastSquares_mem_l1PredictorClass_iff
-- name    : LeastSquares.mem_l1PredictorClass_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:03.24849+00:00
-- url     : https://prove2.me/theorems/c07c10f5-a297-57dc-a74b-693327c927cf
-- title:
--   Least Squares: mem l1 Predictor Class iff
-- statement:
--   Membership characterization for l1PredictorClass
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L47-L50
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L47-L50

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_l1PredictorClass_iff {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ} :
    f ∈ l1PredictorClass d R ↔
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ f = fun x => @inner ℝ _ _ θ x := by sorry
