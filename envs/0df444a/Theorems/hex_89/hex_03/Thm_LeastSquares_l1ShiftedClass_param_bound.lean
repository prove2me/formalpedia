-- Prove2me | Theorems.hex_89.hex_03.Thm_LeastSquares_l1ShiftedClass_param_bound
-- name    : LeastSquares.l1ShiftedClass_param_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:42:47.982723+00:00
-- url     : https://prove2.me/theorems/8903832d-0bf9-56e7-8091-91c08d397e44
-- title:
--   Least Squares: l1 Shifted Class param bound
-- statement:
--   Parameter bound: if h = ⟨Δ, ·⟩ is in H* with both θ and θ* in B₁^d(R),
--   then ‖Δ‖₁ ≤ 2R
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L127-L141
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1ShiftedClass.lean#L127-L141

import Definitions.hex_06.hex_bf.Def_SLT_LeastSquares_L1Regression_L1PredictorClass
import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}

theorem LeastSquares.l1ShiftedClass_param_bound {R : ℝ} {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ_star : l1norm θ_star ≤ R) {h : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hh : h ∈ l1ShiftedClass d R θ_star) :
    ∃ Δ : EuclideanSpace ℝ (Fin d), l1norm Δ ≤ 2 * R ∧
      h = fun x => @inner ℝ _ _ Δ x := by sorry
