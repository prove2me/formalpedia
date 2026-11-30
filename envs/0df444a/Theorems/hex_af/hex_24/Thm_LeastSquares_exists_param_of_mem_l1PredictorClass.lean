-- Prove2me | Theorems.hex_af.hex_24.Thm_LeastSquares_exists_param_of_mem_l1PredictorClass
-- name    : LeastSquares.exists_param_of_mem_l1PredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:33.892353+00:00
-- url     : https://prove2.me/theorems/af244e8d-451e-5d1d-b5bd-1d37ee4893b4
-- title:
--   Least Squares: exists param of mem l1 Predictor Class
-- statement:
--   Get the parameter θ from a function in l1PredictorClass
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L160-L164
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L160-L164

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.exists_param_of_mem_l1PredictorClass {f : (EuclideanSpace ℝ (Fin d)) → ℝ} {R : ℝ}
    (hf : f ∈ l1PredictorClass d R) :
    ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧ ∀ x, f x = @inner ℝ _ _ θ x := by sorry
