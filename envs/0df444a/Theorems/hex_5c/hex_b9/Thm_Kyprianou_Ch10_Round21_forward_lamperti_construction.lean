-- Prove2me | Theorems.hex_5c.hex_b9.Thm_Kyprianou_Ch10_Round21_forward_lamperti_construction
-- name    : Kyprianou.Ch10.Round21.forward_lamperti_construction
-- status  : Open
-- author  : @pageman
-- created : 2026-12-08T03:33:04.146542+00:00
-- url     : https://prove2.me/theorems/5cb9a2e6-6b16-5171-9170-5f80292a293a
-- title:
--   The forward Lamperti construction
-- statement:
--   The forward half of Theorem 10.2: from a Levy path with independent killing, build the CSBP whose path is the forward time change, with the same one-time laws. The target is the leaf result_10_2_forward. The measurability of the forward shift is already Proved in the Chapter 10 namespace as Kyprianou.Ch10.LampertiMeas.lampertiForward_measurable; the Chapter 1 lampertiForward cards are transplant candidates only, because they shift the natural-number valued PopulationLaws model rather than the mass-valued one.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The forward Lamperti construction: from a Levy path with independent
killing, build the CSBP whose path is the forward time change, with the same
one-time laws.  This is the forward half of Theorem 10.2, the leaf
`result_10_2_forward`. -/

theorem Kyprianou.Ch10.Round21.forward_lamperti_construction :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
      Levy.HasLevyLaw X → IndependentKilling X kill →
      HasKilledLaplaceExponent X kill T →
      ∃ (ΩY : Type) (mY : MeasurableSpace ΩY) (Y : CSBPRaw ΩY),
        HasBranching Y ∧ HasPathMarkov Y ∧ HasCadlagPaths Y ∧
        HasIdentifiedMechanism Y T ∧
        Measurable (fun ω : Ω => fun t : Time => lampertiForward X kill ω t) ∧
        Measurable (fun ω : ΩY => fun t : Time => Y.process t ω) ∧
        (∀ x : Time, 0 < x →
          (X.law (x : ℝ)).map
            (fun ω : Ω => fun t : Time => lampertiForward X kill ω t) =
          (Y.law x).map
            (fun ω : ΩY => fun t : Time => Y.process t ω)) := by
  sorry
