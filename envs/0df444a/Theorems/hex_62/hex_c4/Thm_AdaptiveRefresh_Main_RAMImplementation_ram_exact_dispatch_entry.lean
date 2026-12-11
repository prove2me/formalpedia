-- Prove2me | Theorems.hex_62.hex_c4.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_dispatch_entry
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_exact_dispatch_entry
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:11:12.587821+00:00
-- url     : https://prove2.me/theorems/62c41f0f-061d-59c4-af84-7cb8d4f3f502
-- title:
--   Dispatch to exact storage
-- statement:
--   For a sparse input or a sampling rate of one, the dispatched online program reaches the exact-storage entry with its live graph intact, no outputs, and the stated bound on work.

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_exact_dispatch_entry (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ edge ∈ G, edge.weight = 1) (hη : 0 < η)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1) :
    ∃ k ≤ 47+25*G.length+(12*n+15*G.length+8+
      (6*((max 2 m).log2+1)+((max 2 m).log2+1)*(5*(max 2 m).log2+10)+32)),
      let s := interaction (sampledRefreshProgram K) n m 0 T η G true S ω k
      s.machine.pc = 143 ∧ s.work = k ∧ s.machine.halted = false ∧
      s.machine.nr 0 = 0 ∧ s.done = false ∧ s.G = G ∧ s.outputs = [] := by sorry
