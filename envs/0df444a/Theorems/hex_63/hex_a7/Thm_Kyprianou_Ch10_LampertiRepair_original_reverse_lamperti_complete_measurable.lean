-- Prove2me | Theorems.hex_63.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete_measurable
-- name    : Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:58:29.60749+00:00
-- url     : https://prove2.me/theorems/63a75af4-1584-5a0d-8c71-addb75a98147
-- title:
--   Theorem 10.2 reverse: the original extension has a measurable independent killing clock
-- statement:
--   The normalized source at each positive start restores the raw driver and killing jointly. Assemble these couplings so the original population projection matches at every time almost surely.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable (T : Mechanism.Parameters) :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ Y : CSBPRaw Ω,
        HasBranching Y → HasPathMarkov Y → StageDPathwise.HasAlmostSureCadlag Y →
        HasIdentifiedMechanism Y T →
        ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
          letI : MeasurableSpace Ω' := m'
          ∃ (lift : Ω' → Ω) (X : Levy.PositiveJumpPaths Ω') (ζ : Ω' → Mass),
            Measurable lift ∧ Measurable ζ ∧ Levy.HasLevyLaw X ∧
            IndependentKilling X ζ ∧ HasKilledLaplaceExponent X ζ T ∧
            (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
            (∀ x : Time, 0 < x → (X.law (x : ℝ)).map lift = Y.law x) ∧
            ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
              Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
                lampertiReverse Y (lift w) t := by
  sorry
