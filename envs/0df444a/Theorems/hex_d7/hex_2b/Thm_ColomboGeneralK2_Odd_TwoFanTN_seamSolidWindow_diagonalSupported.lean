-- Prove2me | Theorems.hex_d7.hex_2b.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_diagonalSupported
-- name    : ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:09.204128+00:00
-- url     : https://prove2.me/theorems/d72b4bd9-326b-414b-a415-e05d0145c5ae
-- title:
--   Two Fan TN: seam Solid Window diagonal Supported
-- statement:
--   The Two Fan TN construction uses the seam Solid Window diagonal Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L186-L196
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L186-L196

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_diagonalSupported (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanRows
      (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanCols := by sorry
