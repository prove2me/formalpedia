-- Prove2me | Theorems.hex_a7.hex_a7.Thm_AdaptiveRefresh_Main_RAMImplementation_halfLinkKernel_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.halfLinkKernel_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:16:30.916721+00:00
-- url     : https://prove2.me/theorems/a7a70d26-826f-5ce8-81c7-313b3eb0dbc5
-- title:
--   halfLink kernel correctness
-- statement:
--   Linking an incident half-edge preserves the list invariant and takes at most ten RAM steps.

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState
import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.halfLinkKernel_correct (s : ArithmeticState) (headAddr nextBase prevBase h bound : ℕ)
    (elems : List ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (h90 : s.nr 90 = headAddr) (h91 : s.nr 91 = nextBase) (h92 : s.nr 92 = prevBase)
    (h93 : s.nr 93 = h) (hpos : 0 < h) (hbnd : h < bound) (hnew : h ∉ elems)
    (helb : ∀ x ∈ elems, x < bound)
    (hinv : HalfListInv s.nm headAddr nextBase prevBase elems)
    (hdisjHeadNext : ∀ x < bound, headAddr ≠ nextBase + x)
    (hdisjHeadPrev : ∀ x < bound, headAddr ≠ prevBase + x)
    (hdisjNextPrev : ∀ x < bound, ∀ y < bound, nextBase + x ≠ prevBase + y) :
    ∃ steps ≤ 10,
      let a := (arithmeticStep halfLinkKernel)^[steps] s
      a.pc = 10 ∧ a.halted = false ∧ a.rm = s.rm ∧
      (∀ r < 90, a.nr r = s.nr r) ∧ (∀ r ∈ ([90, 91, 92, 93] : List ℕ), a.nr r = s.nr r) ∧
      HalfListInv a.nm headAddr nextBase prevBase (h :: elems) ∧
      (∀ addr, addr ≠ headAddr → addr ≠ nextBase + h → addr ≠ prevBase + h →
        addr ≠ prevBase + elems.headD 0 → a.nm addr = s.nm addr) := by sorry
