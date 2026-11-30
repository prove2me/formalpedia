-- Prove2me | Theorems.hex_53.hex_6d.Thm_SeveralComplexVariables_cauchyTransform_zero_eq
-- name    : SeveralComplexVariables.cauchyTransform_zero_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:20.782884+00:00
-- url     : https://prove2.me/theorems/536d17ee-1dc2-55fe-8d3a-1df51bb3f699
-- title:
--   Several Complex Variables: cauchy Transform zero eq
-- statement:
--   The zeroth Cauchy transform equals the original function in the open polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L206-L212
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyCoefficients.lean#L206-L212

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

theorem SeveralComplexVariables.cauchyTransform_zero_eq {f : (Fin d → ℂ) → E} {c w : Fin d → ℂ} {R : Fin d → ℝ}
    (hR : ∀ i, 0 < R i) (hw : w ∈ polydiscWithRadii c R)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) : cauchyTransform f c R 0 w = f w := by sorry
