-- Prove2me | Theorems.hex_65.hex_97.Thm_Kyprianou_Ch10_LampertiRepair_original_finite_reciprocal_future_factor
-- name    : Kyprianou.Ch10.LampertiRepair.original_finite_reciprocal_future_factor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:19:04.190653+00:00
-- url     : https://prove2.me/theorems/65975a24-2be6-5a0a-95e6-91b829ac33b1
-- title:
--   The finite actual reciprocal clock has the whole strong Markov future
-- statement:
--   Disintegrate the stopped right-history law into bounded slices, apply the exact capped strong Markov future at each slice, and exhaust the finite clocks.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.original_finite_reciprocal_future_factor {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (A : Set Ω)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hA0 : MeasurableSet A)
    (hA : ∀ r j : Time, r < j → MeasurableSet[levyNaturalPast X j]
      (A ∩ {w | Clock.inverse (Clock.reciprocal X.path w) u ≤ (r : Mass)})) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let V := fun w t => X.path (θ w).toNNReal w - X.path ((θ w).toNNReal+t) w
    let Q := (X.law x).map (fun w t => X.path 0 w - X.path t w)
    ∀ C : Set (Time → ℝ), MeasurableSet C →
      X.law x ((A ∩ {w | θ w ≠ ⊤}) ∩ V ⁻¹' C) =
        X.law x (A ∩ {w | θ w ≠ ⊤}) * Q C := by
  sorry
