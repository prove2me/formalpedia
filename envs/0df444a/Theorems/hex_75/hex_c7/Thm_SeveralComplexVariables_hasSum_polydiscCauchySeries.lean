-- Prove2me | Theorems.hex_75.hex_c7.Thm_SeveralComplexVariables_hasSum_polydiscCauchySeries
-- name    : SeveralComplexVariables.hasSum_polydiscCauchySeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:05:37.3762+00:00
-- url     : https://prove2.me/theorems/75c743dc-c28f-4dde-a066-a182487efcf3
-- title:
--   Several Complex Variables: has Sum polydisc Cauchy Series
-- statement:
--   The Cauchy series converges to the function at every point of the open polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L574-L582
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L574-L582

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.hasSum_polydiscCauchySeries {d : ℕ}
    {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hh : ∀ i, ‖h i‖ < R) (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasSum (fun n => polydiscCauchySeries f c R n (fun _ => h)) (f (c + h)) := by sorry
