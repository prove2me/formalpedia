-- Prove2me | Theorems.hex_5b.hex_ac.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_init_header
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_init_header
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:02:22.967094+00:00
-- url     : https://prove2.me/theorems/5bac90f2-b38e-5a69-b76e-46ff5016fdd6
-- title:
--   RAM input initialization and dispatch header
-- statement:
--   The initialization reads all input edges and the accuracy parameter and reaches the correct dispatch address within the stated input-size budget.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_init_header (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (tail : OnlineProgram) (hg : ValidGraph n G) (hm : G.length ≤ m) :
    ∃ k ≤ 46+25*G.length,
      let s := interaction (initDispatchProgram K tail) n m 0 T η G true S ω k
      InitDispatchState n m G s ∧ s.work = k ∧
        s.machine.pc = (if G.length = 0 then 142 else 55) ∧
        s.machine.nr 18 = (canonicalSampledBases n m).halfEdgeIdxBase+(2*m+1) ∧
        s.machine.rr 45 = η := by sorry
