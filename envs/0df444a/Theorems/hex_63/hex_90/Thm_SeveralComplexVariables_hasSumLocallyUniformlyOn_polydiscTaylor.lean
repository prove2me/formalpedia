-- Prove2me | Theorems.hex_63.hex_90.Thm_SeveralComplexVariables_hasSumLocallyUniformlyOn_polydiscTaylor
-- name    : SeveralComplexVariables.hasSumLocallyUniformlyOn_polydiscTaylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:09.173181+00:00
-- url     : https://prove2.me/theorems/6390b458-c689-5888-be06-323ed1da7177
-- title:
--   Several Complex Variables: has Sum Locally Uniformly On polydisc Taylor
-- statement:
--   The multi-index Taylor expansion converges locally uniformly throughout its polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L216-L238
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L216-L238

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

theorem SeveralComplexVariables.hasSumLocallyUniformlyOn_polydiscTaylor {f : (Fin d → ℂ) → E} {c : Fin d → ℂ}
    {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) :
    HasSumLocallyUniformlyOn
      (fun (m : Fin d → ℕ) h => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m)
      (fun h => f (c + h)) (polydiscWithRadii 0 R) := by sorry
