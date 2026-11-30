-- Prove2me | Theorems.hex_5c.hex_41.Thm_SeveralComplexVariables_polydisc_cauchy
-- name    : SeveralComplexVariables.polydisc_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:17.680947+00:00
-- url     : https://prove2.me/theorems/5c41cd0e-dd99-4546-a59b-0edf5c3fdd78
-- title:
--   Several Complex Variables: polydisc cauchy
-- statement:
--   Equal-radius compatibility form of the polydisc Cauchy formula.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L174-L181
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyIntegral.lean#L174-L181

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

theorem SeveralComplexVariables.polydisc_cauchy {n : ℕ} {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : ℝ}
    (hR : 0 < R) (hw : ∀ i, ‖w i - c i‖ < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i)) :
    ((2 * π * I : ℂ) ^ n)⁻¹ •
      torusIntegral (fun z => (∏ i, (z i - w i)⁻¹) • f z) c (fun _ => R) = f w := by sorry
