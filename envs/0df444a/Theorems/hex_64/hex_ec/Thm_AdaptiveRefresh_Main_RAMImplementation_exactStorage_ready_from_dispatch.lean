-- Prove2me | Theorems.hex_64.hex_ec.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_ready_from_dispatch
-- name    : AdaptiveRefresh.Main.RAMImplementation.exactStorage_ready_from_dispatch
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:11:21.166281+00:00
-- url     : https://prove2.me/theorems/64ec564c-c93f-5d95-b8f6-7e8fdff5cff9
-- title:
--   Initialize exact storage after dispatch
-- statement:
--   Starting at the initialization instruction, the program packs the unit-weight graph and builds the ID index in ten instructions plus twenty-two per input edge, preserving the live graph and the empty output list.

import Definitions.hex_72.hex_0a.Def_AdaptiveRefresh_Main_RAMExactState
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.exactStorage_ready_from_dispatch (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (seed : InteractionState)
    (hpc : seed.machine.pc = 0) (hh : seed.machine.halted = false)
    (hz : seed.machine.nr 0 = 0) (hd : seed.done = false)
    (hlive : seed.G = G) (hout : seed.outputs = [])
    (hg : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
    let v := step^[10+22*G.length] seed
    ExactStorageReady (3*G.length+1) v ∧ v.G = G ∧ v.outputs = [] ∧
      v.work = seed.work+10+22*G.length := by sorry
