-- Prove2me | Theorems.hex_d2.hex_04.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_replay_observables
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_replay_observables
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:30:24.228134+00:00
-- url     : https://prove2.me/theorems/d2044af1-b3bb-5f3f-a033-ab4e1a86ec52
-- title:
--   Measurable observations of the RAM at a fixed clock
-- statement:
--   For a measurable adversary and tape, the observed registers, termination flags, draw count, and query packet are measurable at each fixed machine step.

import Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_replay_observables {α : Type*} [MeasurableSpace α] (P : OnlineProgram) (n m T k : ℕ)
    (η : ℝ) (G : Graph) (S : Strategy) (hS : Measurable S)
    (tape : α → ℕ → ℝ) (htape : Measurable tape) :
    let s := fun x => interaction P n m 0 T η G true S (tape x) k
    Measurable (fun x => (s x).done) ∧ Measurable (fun x => (s x).machine.halted) ∧
      Measurable (fun x => (s x).machine.pc) ∧ Measurable (fun x => (s x).machine.nr 40) ∧
      Measurable (fun x => (s x).history.2.2.length) ∧ Measurable (fun x => queryPacket (s x)) := by sorry
