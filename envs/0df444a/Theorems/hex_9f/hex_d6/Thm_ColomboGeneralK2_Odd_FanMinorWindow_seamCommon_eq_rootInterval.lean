-- Prove2me | Theorems.hex_9f.hex_d6.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_rootInterval
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_rootInterval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:09.567507+00:00
-- url     : https://prove2.me/theorems/9fd6e0a1-ee3e-45fe-b20c-d018e0bc8040
-- title:
--   Fan Minor Window: seam Common eq root Interval
-- statement:
--   The Fan Minor Window construction uses the seam Common eq root Interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L150-L163
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L150-L163

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_rootInterval (W : FanMinorWindow D) (hq : 0 < W.q)
    (y : ℝ) :
    W.seamCommon hq y =
      ∏ k ∈ Ico W.q (m - 1), (y - W.seamKnot k) := by sorry
