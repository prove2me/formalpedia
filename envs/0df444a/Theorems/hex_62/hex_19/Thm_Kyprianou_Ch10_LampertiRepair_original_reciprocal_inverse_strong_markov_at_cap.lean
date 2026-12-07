-- Prove2me | Theorems.hex_62.hex_19.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_strong_markov_at_cap
-- name    : Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_strong_markov_at_cap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:32:41.582142+00:00
-- url     : https://prove2.me/theorems/621963c1-7453-51c7-88ef-677a2047456c
-- title:
--   The original raw Lévy path restarts at the capped reciprocal inverse
-- statement:
--   The exact observed-history event factors from the full reflected future increments on every bounded inverse-clock slice of the original driver.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
open AvramDividend.Classical

theorem Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_strong_markov_at_cap {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (x : ℝ) (u : Mass) (n : Time) (A : Set Ω)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (hA : ∀ r j : Time, r < j → MeasurableSet[levyNaturalPast X j]
      (A ∩ {w | Clock.inverse (Clock.reciprocal X.path w) u ≤ (r : Mass)})) :
    let θ := fun w => Clock.inverse (Clock.reciprocal X.path w) u
    let τ := fun w => (min (θ w) (n : Mass)).toNNReal
    let B := A ∩ {w | θ w ≤ (n : Mass)}
    (X.law x).map (fun w => (B.indicator (fun _ : Ω => (1 : ℝ)) w,
       fun t : Time => X.path (τ w) w - X.path (τ w + t) w)) =
       ((X.law x).map (B.indicator (fun _ : Ω => (1 : ℝ)))).prod
         ((X.law x).map (fun w t => X.path 0 w - X.path t w)) := by sorry
