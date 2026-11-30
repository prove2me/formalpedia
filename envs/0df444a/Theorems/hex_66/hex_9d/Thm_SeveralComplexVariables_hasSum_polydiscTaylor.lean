-- Prove2me | Theorems.hex_66.hex_9d.Thm_SeveralComplexVariables_hasSum_polydiscTaylor
-- name    : SeveralComplexVariables.hasSum_polydiscTaylor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:14.870149+00:00
-- url     : https://prove2.me/theorems/669dec10-2844-4832-8387-dfc0d117512b
-- title:
--   Several Complex Variables: has Sum polydisc Taylor
-- statement:
--   The full multi-index Taylor expansion on a polydisc with separate radii. The sum
--   is indexed by all multi-indices, and therefore does not depend on a summation order.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L125-L160
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/PolydiscTaylor.lean#L125-L160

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

theorem SeveralComplexVariables.hasSum_polydiscTaylor {f : (Fin d → ℂ) → E} {c h : Fin d → ℂ}
    {R : Fin d → ℝ} {M : ℝ} (hR : ∀ i, 0 < R i) (hh : ∀ i, ‖h i‖ < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i))
    (hM : ∀ z ∈ closedPolydiscWithRadii c R, ‖f z‖ ≤ M) :
    HasSum (fun m : Fin d → ℕ => (∏ i, h i ^ m i) • polydiscCauchyCoeffWithRadii f c R m)
      (f (c + h)) := by sorry
