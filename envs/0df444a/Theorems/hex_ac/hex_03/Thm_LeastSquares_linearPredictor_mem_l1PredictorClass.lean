-- Prove2me | Theorems.hex_ac.hex_03.Thm_LeastSquares_linearPredictor_mem_l1PredictorClass
-- name    : LeastSquares.linearPredictor_mem_l1PredictorClass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:17:18.570741+00:00
-- url     : https://prove2.me/theorems/ac0315ce-593c-5bd3-b71e-ab75388388be
-- title:
--   Least Squares: linear Predictor mem l1 Predictor Class
-- statement:
--   Any linear predictor (without norm constraint) is in l1PredictorClass for large enough R
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L102-L105
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1PredictorClass.lean#L102-L105

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.linearPredictor_mem_l1PredictorClass {θ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hθ : l1norm θ ≤ R) :
    (fun x => @inner ℝ _ _ θ x) ∈ l1PredictorClass d R := by sorry
