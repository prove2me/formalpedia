-- Prove2me | Theorems.hex_7a.hex_fa.Thm_LeastSquares_mem_l1ShiftedClass_of_delta
-- name    : LeastSquares.mem_l1ShiftedClass_of_delta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:18:00.454971+00:00
-- url     : https://prove2.me/theorems/7afa626d-086f-5975-bd41-90afd24f9291
-- title:
--   Least Squares: mem l1 Shifted Class of delta
-- statement:
--   Alternative characterization: l1ShiftedClass contains functions ⟨Δ, ·⟩
--   where θ* + Δ ∈ B₁^d(R), which implies ‖Δ‖₁ ≤ 2R
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L145-L153
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L145-L153

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.mem_l1ShiftedClass_of_delta {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    {Δ : EuclideanSpace ℝ (Fin d)}
    (hsum : l1norm (θ_star + Δ) ≤ R) :
    (fun x => @inner ℝ _ _ Δ x) ∈ l1ShiftedClass d R θ_star := by sorry
