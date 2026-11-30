-- Prove2me | Theorems.hex_c0.hex_e9.Thm_SeveralComplexVariables_hasFPowerSeriesOnBall_polydiscCauchy_full
-- name    : SeveralComplexVariables.hasFPowerSeriesOnBall_polydiscCauchy_full
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:08.498786+00:00
-- url     : https://prove2.me/theorems/c0e9e148-3e2e-5c4a-84f0-e197a7c25479
-- title:
--   Several Complex Variables: has FPower Series On Ball polydisc Cauchy full
-- statement:
--   The Cauchy series represents the function on the full open supremum-norm ball,
--   not just the half-radius ball needed by the original Osgood proof.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L586-L610
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchySeries.lean#L586-L610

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

theorem SeveralComplexVariables.hasFPowerSeriesOnBall_polydiscCauchy_full {d : ℕ}
    {f : (Fin d → ℂ) → E} {c : Fin d → ℂ} {R M : ℝ} (hR : 0 < R)
    (hfc : ContinuousOn f (closedPolydisc c R))
    (hfa : ∀ z ∈ closedPolydisc c R, ∀ i,
      AnalyticAt ℂ (fun x => f (update z i x)) (z i))
    (hM : ∀ z ∈ closedPolydisc c R, ‖f z‖ ≤ M) :
    HasFPowerSeriesOnBall f (polydiscCauchySeries f c R) c (ENNReal.ofReal R) := by sorry
