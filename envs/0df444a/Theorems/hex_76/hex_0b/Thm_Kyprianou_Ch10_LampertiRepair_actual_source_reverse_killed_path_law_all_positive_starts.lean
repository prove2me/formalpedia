-- Prove2me | Theorems.hex_76.hex_0b.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_killed_path_law_all_positive_starts
-- name    : Kyprianou.Ch10.LampertiRepair.actual_source_reverse_killed_path_law_all_positive_starts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:27:15.129363+00:00
-- url     : https://prove2.me/theorems/760b7861-20de-5d12-9a2e-14b228715365
-- title:
--   The actual reverse Lamperti population has the genuine stopped driver law at every positive start
-- statement:
--   Combine the actual source occupation history, independent splice, matched killed law, and exact strict-cut readout. Equality is on the whole encoded path space.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_source_reverse_killed_path_law_all_positive_starts {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) :
    ∃ (Λ : Type) (m : MeasurableSpace Λ),
      letI : MeasurableSpace Λ := m
      ∃ (X : Levy.PositiveJumpPaths Λ) (ζ : Λ → Mass),
        Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧
        HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        ∀ x : Time, 0 < x →
          (Y.law x).map (fun w t => encodeKilled (lampertiReverse Y w t)) =
            (X.law (x : ℝ)).map (fun w t => encodeKilled
              (Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w)) := by
  sorry
