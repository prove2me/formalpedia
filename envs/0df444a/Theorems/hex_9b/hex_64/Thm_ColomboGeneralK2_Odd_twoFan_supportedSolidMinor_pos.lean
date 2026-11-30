-- Prove2me | Theorems.hex_9b.hex_64.Thm_ColomboGeneralK2_Odd_twoFan_supportedSolidMinor_pos
-- name    : ColomboGeneralK2.Odd.twoFan_supportedSolidMinor_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:15.279504+00:00
-- url     : https://prove2.me/theorems/9b64328a-89a5-4c35-938b-55b2713dd66f
-- title:
--   Odd: two Fan supported Solid Minor pos
-- statement:
--   Every supported consecutive solid minor of the raw two-fan coefficient
--   matrix is strictly positive.  The ambient consecutive column interval is
--   classified at the unique boundary between the left and right fans.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L235-L297
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L235-L297

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.twoFan_supportedSolidMinor_pos {m : Nat} (D : TwoFanData m) :
    SupportedSolidMinorsPositive (twoFanCoefficientMatrix_intervalSupport D) := by sorry
