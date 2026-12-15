-- Prove2me | Theorems.hex_b9.hex_a9.Thm_AdaptiveRefresh_Main_Reduction_contextMemoryCode_virtual
-- name    : AdaptiveRefresh.Main.Reduction.contextMemoryCode_virtual
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T20:40:08.54674+00:00
-- url     : https://prove2.me/theorems/b9a97cde-13f4-5bae-8916-ac638d75a7b4
-- title:
--   Correctness of virtual reads and writes in the expander scheduler
-- statement:
--   With address width $b$, the memory routine finishes in $4b+7$ steps. It reads or updates the selected context's address in the chosen bank and preserves the other contexts' memory views.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem contextMemoryCode_virtual (realBank store : Bool) (s : ArithmeticState)
    {offset bits context address : ℕ}
    (hpc : s.pc = 0) (hh : s.halted = false) (hc : context < 2 ^ bits)
    (hAddress : s.nr 0 = offset + address) (hContext : s.nr 1 = context) (hBits : s.nr 2 = bits) :
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * bits + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then contextBankView s.nm offset bits context address
        else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then contextBankView s.rm offset bits context address
        else s.rr 7) ∧
      ∀ other < 2 ^ bits,
        contextBankView t.nm offset bits other =
          (if !realBank && store && decide (other = context) then
            Function.update (contextBankView s.nm offset bits other) address (s.nr 7)
          else contextBankView s.nm offset bits other) ∧
        contextBankView t.rm offset bits other =
          (if realBank && store && decide (other = context) then
            Function.update (contextBankView s.rm offset bits other) address (s.rr 7)
          else contextBankView s.rm offset bits other) := by sorry

end AdaptiveRefresh.Main.Reduction
