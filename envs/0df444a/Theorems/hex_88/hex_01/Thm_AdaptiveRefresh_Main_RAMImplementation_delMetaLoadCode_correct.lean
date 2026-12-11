-- Prove2me | Theorems.hex_88.hex_01.Thm_AdaptiveRefresh_Main_RAMImplementation_delMetaLoadCode_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.delMetaLoadCode_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:26:34.076279+00:00
-- url     : https://prove2.me/theorems/8801a039-ada0-5f96-a717-1ebecbf2b5c8
-- title:
--   delMetaLoadCode_correct
-- statement:
--   The deletion header locates the removed edge's slot and identifies the edge moved into it.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.delMetaLoadCode_correct (b : SampledBases) (s : ArithmeticState)
    (idx k pos1 movedIdx : ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h101 : s.nr 101 = b.slotIdxBase) (h102 : s.nr 102 = b.hSlot1Base)
    (h20 : s.nr 20 = idx)
    (hk : s.nm 0 = k) (hpos : s.nm (b.hSlot1Base + idx) = pos1)
    (hmoved : s.nm (b.slotIdxBase + (k - 1)) = movedIdx) :
    ∃ s1, (arithmeticStep delMetaLoadCode)^[10] s = s1 ∧
      s1.pc = 10 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 21 = k - 1 ∧ s1.nr 22 = pos1 - 1 ∧ s1.nr 23 = 1 ∧
      s1.nr 27 = pos1 ∧ s1.nr 28 = movedIdx ∧
      s1.nr 30 = b.hSlot1Base ∧ s1.nr 31 = b.hSlot1Base + idx ∧ s1.nr 32 = b.slotIdxBase := by sorry
