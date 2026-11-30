-- Prove2me | Theorems.hex_72.hex_36.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_rows_comp
-- name    : ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_rows_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:37.649677+00:00
-- url     : https://prove2.me/theorems/723671be-56c7-51b6-9653-ff3842a8f402
-- title:
--   Two Fan TN: seam Solid Window rows comp
-- statement:
--   The Two Fan TN construction uses the seam Solid Window rows comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L103-L120
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L103-L120

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_rows_comp (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanRows =
      (seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol).toOrderEmbedding.comp
        (intervalOrderEmb rowStart hrow) := by sorry
