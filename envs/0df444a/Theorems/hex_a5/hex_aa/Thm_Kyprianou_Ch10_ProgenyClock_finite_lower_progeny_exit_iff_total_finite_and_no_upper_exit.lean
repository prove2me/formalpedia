-- Prove2me | Theorems.hex_a5.hex_aa.Thm_Kyprianou_Ch10_ProgenyClock_finite_lower_progeny_exit_iff_total_finite_and_no_upper_exit
-- name    : Kyprianou.Ch10.ProgenyClock.finite_lower_progeny_exit_iff_total_finite_and_no_upper_exit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:50:24.600661+00:00
-- url     : https://prove2.me/theorems/a5aaa5c2-05eb-5f9f-b609-d389f736fe77
-- title:
--   Lower progeny exit is finite total progeny without an earlier upper exit
-- statement:
--   Use the stopped-to-total integral identity under absorption and complement the strict upper ordering, retaining the case where both physical clocks are infinite.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3)

theorem Kyprianou.Ch10.ProgenyClock.finite_lower_progeny_exit_iff_total_finite_and_no_upper_exit {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a : Time)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    w ∈ LowerProgenyExitV3 Y a ↔ (¬ upcross Y a w < extinction Y w) ∧
      Progeny.total Y.process w < ⊤ := by
  sorry
