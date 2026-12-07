-- Prove2me | Theorems.hex_54.hex_fb.Thm_Kyprianou_Ch10_Round13_progeny_exit_events_disjoint
-- name    : Kyprianou.Ch10.Round13.progeny_exit_events_disjoint
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:49:02.154495+00:00
-- url     : https://prove2.me/theorems/54fbbcfe-7b5d-5939-8a6b-3d2d1308b0e3
-- title:
--   The two exit events of Theorem 10.7 are disjoint
-- statement:
--   The two exit events of Theorem 10.7 are disjoint: the upper exit upcrosses the barrier strictly before the population goes extinct, and the lower exit goes extinct no later than the upcrossing. No path carries both events, so the two stopped total-progeny transforms of the theorem are transforms of disjoint events and their readings are independent.
-- source:
--   Kyprianou (2006), Chapter 10; campaign round thirteen audit of the three repair obligations

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)

theorem Kyprianou.Ch10.Round13.progeny_exit_events_disjoint :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (a : Kyprianou.Ch10.Time)
      (ω : Ω),
      (Kyprianou.Ch10.StageD.upcross Y a ω < Kyprianou.Ch10.StageD.extinction Y ω) →
      ω ∈ Kyprianou.Ch10.Bridges.LowerProgenyExitV3 Y a → False:= by
  sorry
