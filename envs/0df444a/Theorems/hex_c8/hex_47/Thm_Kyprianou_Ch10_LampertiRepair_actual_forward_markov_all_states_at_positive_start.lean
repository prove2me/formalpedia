-- Prove2me | Theorems.hex_c8.hex_47.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_markov_all_states_at_positive_start
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_markov_all_states_at_positive_start
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:00:37.243315+00:00
-- url     : https://prove2.me/theorems/c84780c7-61bf-5d45-9471-fdf4a7eb30e2
-- title:
--   The actual forward Lamperti path has its full transition law at a positive start
-- statement:
--   Combine exact stopped positive-state Markov with true zero and infinite absorption on the original histories.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_markov_all_states_at_positive_start {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : Time) (hx : 0 < x) (s t : Time)
    (A : Set Ω) (B : Set Mass) (hB : MeasurableSet B)
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun w (r : {a : Time // a ≤ s}) => lampertiForward X kill w r.1) inferInstance] A) :
    let Y := fun t w => lampertiForward X kill w t
    let K (z : Mass) := if z = ⊤ then Measure.dirac (⊤ : Mass)
      else if z = 0 then Measure.dirac (0 : Mass)
      else (X.law (z.toNNReal : ℝ)).map (Y t)
    (X.law (x : ℝ)) (A ∩ {w | Y (s+t) w ∈ B}) =
      ∫⁻ w in A, K (Y s w) B ∂X.law (x : ℝ) := by
  sorry
