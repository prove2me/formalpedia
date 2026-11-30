-- Prove2me | Theorems.hex_c5.hex_33.Thm_SeveralComplexVariables_hasSumUniformlyOn_polydiscTaylor
-- name    : SeveralComplexVariables.hasSumUniformlyOn_polydiscTaylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:56.652377+00:00
-- url     : https://prove2.me/theorems/c533bb31-c67c-486c-a8ec-7e9d76677344
-- title:
--   Several Complex Variables: has Sum Uniformly On polydisc Taylor
-- statement:
--   Uniform convergence of the Taylor series on every strictly smaller closed polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L189-L213
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L189-L213

module
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Definitions.hex_29.hex_a0.Def_SeveralComplexVariables_PolydiscTaylor
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.hasSumUniformlyOn_polydiscTaylor {f : (Fin d → ℂ) → E} {c : Fin d → ℂ}
    {R s : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hs : ∀ i, 0 ≤ s i) (hsR : ∀ i, s i < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) :
    HasSumUniformlyOn
      (fun (m : Fin d → ℕ) h => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m)
      (fun h => f (c + h)) (closedPolydiscWithRadii 0 s) := by sorry
