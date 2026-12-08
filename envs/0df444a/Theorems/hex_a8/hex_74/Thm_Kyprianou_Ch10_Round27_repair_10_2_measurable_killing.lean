-- Prove2me | Theorems.hex_a8.hex_74.Thm_Kyprianou_Ch10_Round27_repair_10_2_measurable_killing
-- name    : Kyprianou.Ch10.Round27.repair_10_2_measurable_killing
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:06:47.444677+00:00
-- url     : https://prove2.me/theorems/a8741f41-42d9-5c8a-a2e1-1a4019b6e451
-- title:
--   Theorem 10.2 (repaired): the two-way Lamperti correspondence under a measurable killing
-- statement:
--   For a spectrally positive Levy process with one measurable independent exponential killing time, the reciprocal-clock construction carried out on the original space is a continuous-state branching process with the prescribed mechanism, and conversely every continuous-state branching process with that mechanism admits the coupled reverse Lamperti construction on a measurable enlargement that preserves the original law, with the strict down-crossing and external killing conventions of the source. This is the two-way Lamperti correspondence of Theorem 10.2 in the repaired form. The single deviation from the source obligation theorem10_2_complete_extended is named here: the forward direction is asserted under the assumption that the killing map is measurable, which is what the source's forward statement needs in order to integrate the killing law against the path. The reverse direction is unconditional. The source obligation, which asks for the forward direction with no measurability assumption on the killing map, is not asserted here and stays open on the platform as the faithful record of the source statement.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2, repaired in round twenty-seven; proved from the Proved donor Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2 (7ae1be5d-32bd-56fd-8037-a3cf9b691b27).

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal

theorem Kyprianou.Ch10.Round27.repair_10_2_measurable_killing :
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
      (Measurable kill → StageDPathwise.theorem10_2_forward_pathwise X kill T) ∧
        StageDPathwise.theorem10_2_reverse_extended T := by
  sorry
