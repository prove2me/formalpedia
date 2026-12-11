-- Prove2me | Theorems.hex_d5.hex_7f.Thm_AdaptiveRefresh_Main_RAMImplementation_halfUnlinkKernel_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.halfUnlinkKernel_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:17:34.227188+00:00
-- url     : https://prove2.me/theorems/d57fb7e0-aad3-5df0-aa2d-e3e416e4ab63
-- title:
--   halfUnlink kernel correctness
-- statement:
--   Unlinking an incident half-edge preserves the list invariant and the memory frame under the stated disjointness assumptions.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.halfUnlinkKernel_correct (s : ArithmeticState) (headAddr nextBase prevBase h bound : ℕ)
    (L R : List ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h90 : s.nr 90 = headAddr) (h91 : s.nr 91 = nextBase) (h92 : s.nr 92 = prevBase)
    (h93 : s.nr 93 = h) (helb : ∀ x ∈ L ++ h :: R, x < bound)
    (hinv : HalfListInv s.nm headAddr nextBase prevBase (L ++ h :: R))
    (hdisjHeadNext : ∀ x < bound, headAddr ≠ nextBase + x)
    (hdisjHeadPrev : ∀ x < bound, headAddr ≠ prevBase + x)
    (hdisjNextPrev : ∀ x < bound, ∀ y < bound, nextBase + x ≠ prevBase + y) :
    ∃ steps ≤ 12,
      let a := (arithmeticStep halfUnlinkKernel)^[steps] s
      a.pc = 14 ∧ a.halted = false ∧ a.rm = s.rm ∧
      (∀ r < 90, a.nr r = s.nr r) ∧ (∀ r ∈ ([90, 91, 92, 93] : List ℕ), a.nr r = s.nr r) ∧
      HalfListInv a.nm headAddr nextBase prevBase (L ++ R) ∧
      a.nm (nextBase + h) = 0 ∧ a.nm (prevBase + h) = 0 ∧
      (∀ addr, addr ≠ headAddr → addr ≠ nextBase + h → addr ≠ prevBase + h →
        addr ≠ nextBase + L.getLastD 0 → addr ≠ prevBase + R.headD 0 →
        a.nm addr = s.nm addr) := by sorry
