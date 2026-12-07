-- Prove2me | Theorems.hex_7a.hex_e1.Thm_Kyprianou_Ch10_LampertiRepair_theorem_10_2_measurable_killing_v2
-- name    : Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:41:18.60061+00:00
-- url     : https://prove2.me/theorems/7ae1be5d-32bd-56fd-8037-a3cf9b691b27
-- title:
--   Theorem 10.2: two-way Lamperti correspondence with measurable killing
-- statement:
--   For a spectrally positive Lévy process with one measurable independent exponential killing time, the reciprocal-clock construction on the original space is a continuous-state branching process with the prescribed mechanism. The forward correspondence holds for the entire path almost surely under each positive initial law. Conversely, every continuous-state branching process with that mechanism admits the coupled reverse Lamperti construction on a measurable enlargement that preserves its original law, with exact strict down-crossing and external killing conventions.
-- source:
--   A. E. Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Theorem 10.2.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.theorem_10_2_measurable_killing_v2 :
  ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (T : Mechanism.Parameters),
      (Measurable kill → StageDPathwise.theorem10_2_forward_pathwise X kill T) ∧
        StageDPathwise.theorem10_2_reverse_extended T := by
  sorry
