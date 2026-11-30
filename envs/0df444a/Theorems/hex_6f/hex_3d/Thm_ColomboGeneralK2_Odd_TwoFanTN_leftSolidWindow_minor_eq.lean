-- Prove2me | Theorems.hex_6f.hex_3d.Thm_ColomboGeneralK2_Odd_TwoFanTN_leftSolidWindow_minor_eq
-- name    : ColomboGeneralK2.Odd.TwoFanTN.leftSolidWindow_minor_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:38.770711+00:00
-- url     : https://prove2.me/theorems/6f3d4569-787c-58ed-b698-cb2e9e376a56
-- title:
--   Two Fan TN: left Solid Window minor eq
-- statement:
--   The Two Fan TN construction uses the left Solid Window minor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L198-L207
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L198-L207

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanTN.leftSolidWindow_minor_eq (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m)
    (hcol : colStart + k ≤ 2 * m) :
    (leftSolidWindow D k rowStart colStart hrow hleft).minor =
      matrixMinor (twoFanCoefficientMatrix D)
        (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) := by sorry
