-- Prove2me | Theorems.hex_92.hex_76.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_initial_bases
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_initial_bases
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:47:09.496864+00:00
-- url     : https://prove2.me/theorems/9276cf96-04c3-58f2-8be6-2170ff7149b8
-- title:
--   Initial table registers
-- statement:
--   The initial register setup terminates in twenty-two instructions, establishes all table base addresses, and preserves memory and the interaction history.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_initial_bases (tail : OnlineProgram) (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false) :
    ∃ s2, (onlineStep (sampledInitKernel ++ tail) n m 0 T η G true S ω)^[22] s = s2 ∧
      s2.machine.pc = 22 ∧ s2.machine.halted = false ∧ s2.done = false ∧
      s2.work = s.work + 22 ∧ s2.history = s.history ∧ s2.G = s.G ∧
      s2.outputs = s.outputs ∧ s2.message = s.message ∧
      s2.machine.nm = s.machine.nm ∧ s2.machine.rm = s.machine.rm ∧
      s2.machine.rr = s.machine.rr ∧
      s2.machine.nr 0 = s.machine.nr 0 ∧ s2.machine.nr 11 = 1 ∧
      s2.machine.nr 13 = 0 ∧ s2.machine.nr 14 = 3 ∧
      s2.machine.nr 100 = n ∧ s2.machine.nr 111 = m ∧ s2.machine.nr 112 = G.length ∧
      SampledBaseRegs (canonicalSampledBases n m) s2.machine.nr := by sorry
