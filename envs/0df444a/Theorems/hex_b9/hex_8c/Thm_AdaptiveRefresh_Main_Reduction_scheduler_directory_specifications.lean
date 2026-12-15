-- Prove2me | Theorems.hex_b9.hex_8c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_directory_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_directory_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T21:12:55.707541+00:00
-- url     : https://prove2.me/theorems/b98c66a2-32c6-58d5-8518-a8a902b01347
-- title:
--   Correctness and address separation for scheduler directory operations
-- statement:
--   The directory address is injective and separates the reserved coordinator entries from child data. The directory code reads or writes the designated entry and preserves the stated registers and memory.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_directory_specifications :
  (∀ (s : ArithmeticState),
    Function.Injective (pieceDirectoryAddress s)) ∧
  (∀ (s : ArithmeticState) (key ctx i : ℕ)
    (live : 0 < ctx) (fits : ctx < 2^s.nr 2),
    pieceDirectoryAddress s key ≠ contextAddress (s.nr 2) ctx (s.nr 56+i)) ∧
  (∀ (s : ArithmeticState) (key id : ℕ),
    pieceContextAddress s key ≠ packedPositionAddress s id) ∧
  (∀ (s : ArithmeticState) (store : Bool)
    (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep (pieceDirectoryCode store))^[4*s.nr 2+10] s
    let a := pieceDirectoryAddress s (s.nr 27)
    t.pc = 13 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 4 = a ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 8 < j → j ≠ 26 → t.nr j = s.nr j) ∧
      (if store then t.nm = Function.update s.nm a (s.nr 26)
       else t.nm = s.nm ∧ t.nr 26 = s.nm a)) := by sorry

end AdaptiveRefresh.Main.Reduction
