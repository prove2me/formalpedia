-- Prove2me | Theorems.hex_a1.hex_75.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRightCommon_eq_prod_Ico
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamRightCommon_eq_prod_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:43.601495+00:00
-- url     : https://prove2.me/theorems/a175ee8b-af02-4210-9c8b-40a1befd9796
-- title:
--   Fan Minor Window: seam Right Common eq prod Ico
-- statement:
--   The Fan Minor Window construction uses the seam Right Common eq prod Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L571-L577
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L571-L577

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamRightCommon_eq_prod_Ico (W : FanMinorWindow D)
    (hq : 0 < W.q) (y : ℝ) :
    W.seamRightCommon hq y =
      ∏ h ∈ Ico (W.q - 1) (m - 2), (W.seamKnot (h + 1) - y) := by sorry
