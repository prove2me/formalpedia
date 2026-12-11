-- Prove2me | Theorems.hex_50.hex_75.Thm_AdaptiveRefresh_Main_RAMImplementation_delCopyCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.delCopyCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:24:42.048163+00:00
-- url     : https://prove2.me/theorems/50751262-af33-5f36-8623-190b47651ecf
-- title:
--   delCopyCode_correct
-- statement:
--   The swap-pop deletion copies the last packed edge into the vacant slot and records the stated memory updates.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.delCopyCode_correct (s : ArithmeticState) (tail hole : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h21 : s.nr 21 = tail) (h22 : s.nr 22 = hole) (h23 : s.nr 23 = 1) :
    ∃ s1, (arithmeticStep delCopyCode)^[18] s = s1 ∧
      s1.pc = 18 ∧ s1.halted = false ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      (∀ r < 21, s1.rr r = s.rr r) ∧ (∀ r, 22 ≤ r → s1.rr r = s.rr r) ∧
      s1.nr 20 = s.nr 20 ∧ s1.nr 23 = 1 ∧
      s1.rm = Function.update s.rm hole (s.rm tail) ∧
      s1.nm = Function.update (Function.update (Function.update s.nm
        (3 * hole + 1) (s.nm (3 * tail + 1)))
        (3 * hole + 2) (s.nm (3 * tail + 2)))
        (3 * hole + 3) (s.nm (3 * tail + 3)) := by sorry
