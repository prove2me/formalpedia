-- Prove2me | Theorems.hex_ba.hex_53.Thm_SeveralComplexVariables_iteratedPartialDeriv_cauchyTransform_zero
-- name    : SeveralComplexVariables.iteratedPartialDeriv_cauchyTransform_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:39.465961+00:00
-- url     : https://prove2.me/theorems/ba53e14e-3581-461d-aa9c-ef241baa5522
-- title:
--   Several Complex Variables: iterated Partial Deriv cauchy Transform zero
-- statement:
--   Repeated coordinate differentiation of the zeroth Cauchy transform yields factorials
--   times the corresponding higher Cauchy transform.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L237-L265
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L237-L265

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
omit [CompleteSpace E]

theorem SeveralComplexVariables.iteratedPartialDeriv_cauchyTransform_zero {f : (Fin d → ℂ) → E}
    {c w : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hw : w ∈ polydiscWithRadii c R) (is : List (Fin d)) :
    iteratedPartialDeriv is (cauchyTransform f c R 0) w =
      (∏ j, ((is.count j).factorial : ℂ)) • cauchyTransform f c R (fun j => is.count j) w := by sorry
