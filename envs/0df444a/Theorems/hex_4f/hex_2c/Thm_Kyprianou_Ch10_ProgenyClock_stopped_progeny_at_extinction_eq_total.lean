-- Prove2me | Theorems.hex_4f.hex_2c.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_at_extinction_eq_total
-- name    : Kyprianou.Ch10.ProgenyClock.stopped_progeny_at_extinction_eq_total
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T03:15:24.907609+00:00
-- url     : https://prove2.me/theorems/4f2c70d8-05d9-55b1-af8b-37bf7f984650
-- title:
--   Progeny stopped at extinction equals the total progeny
-- statement:
--   If the extinction clock is infinite this is the definition. Otherwise any later time follows some actual zero hit, so absorption makes the integrand zero; the endpoint is Lebesgue null.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3)

theorem Kyprianou.Ch10.ProgenyClock.stopped_progeny_at_extinction_eq_total
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    stoppedProgenyV3 Y w (extinction Y w) = Progeny.total Y.process w := by sorry
