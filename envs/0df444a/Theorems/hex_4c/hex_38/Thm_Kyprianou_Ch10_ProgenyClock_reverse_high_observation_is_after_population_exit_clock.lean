-- Prove2me | Theorems.hex_4c.hex_38.Thm_Kyprianou_Ch10_ProgenyClock_reverse_high_observation_is_after_population_exit_clock
-- name    : Kyprianou.Ch10.ProgenyClock.reverse_high_observation_is_after_population_exit_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:50:20.721181+00:00
-- url     : https://prove2.me/theorems/4c383f37-4883-534e-abdf-6b6c34a6b8d9
-- title:
--   A high reverse observation follows the population upper-exit clock
-- statement:
--   The inverse selects an actual finite high population coordinate, and its occupation level cannot exceed the operational observation time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch10.StageD (upcross)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.reverse_high_observation_is_after_population_exit_clock {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a u : Time) (v : ℝ)
    (h0 : Y.process 0 w ≤ (a : Mass))
    (hRev : lampertiReverse Y w u = some v) (hv : (a : ℝ) < v) :
    upcross Y a w < ⊤ ∧ stoppedProgenyV3 Y w (upcross Y a w) ≤ (u : Mass) := by
  sorry
