-- Prove2me | Theorems.hex_c4.hex_79.Thm_SeveralComplexVariables_torusIntegrable_cauchyKernel
-- name    : SeveralComplexVariables.torusIntegrable_cauchyKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:29.948703+00:00
-- url     : https://prove2.me/theorems/c4797059-c504-514c-9fe1-a72779a2ba5e
-- title:
--   Several Complex Variables: torus Integrable cauchy Kernel
-- statement:
--   Equal-radius compatibility form of Cauchy-kernel integrability.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L167-L171
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L167-L171

module
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]

theorem SeveralComplexVariables.torusIntegrable_cauchyKernel {n : ℕ} {f : (Fin n → ℂ) → E}
    {c w : Fin n → ℂ} {R : ℝ} (hR : 0 < R) (hw : ∀ i, ‖w i - c i‖ < R)
    (hfc : ContinuousOn f (closedPolydisc c R)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i)⁻¹) • f z) c (fun _ => R) := by sorry
