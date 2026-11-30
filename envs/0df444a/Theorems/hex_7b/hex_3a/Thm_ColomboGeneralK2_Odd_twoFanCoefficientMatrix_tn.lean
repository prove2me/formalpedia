-- Prove2me | Theorems.hex_7b.hex_3a.Thm_ColomboGeneralK2_Odd_twoFanCoefficientMatrix_tn
-- name    : ColomboGeneralK2.Odd.twoFanCoefficientMatrix_tn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:37.724991+00:00
-- url     : https://prove2.me/theorems/7b3a2dd6-b763-5f15-9b3c-e9fc37defacd
-- title:
--   Odd: two Fan Coefficient Matrix tn
-- statement:
--   The raw two-fan coefficient matrix is totally nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L300-L303
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L300-L303

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.twoFanCoefficientMatrix_tn {m : Nat} (D : TwoFanData m) :
    IsTotallyNonnegative (twoFanCoefficientMatrix D) := by sorry
