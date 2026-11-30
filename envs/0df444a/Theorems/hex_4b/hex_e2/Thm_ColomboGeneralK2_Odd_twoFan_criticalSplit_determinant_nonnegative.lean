-- Prove2me | Theorems.hex_4b.hex_e2.Thm_ColomboGeneralK2_Odd_twoFan_criticalSplit_determinant_nonnegative
-- name    : ColomboGeneralK2.Odd.twoFan_criticalSplit_determinant_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:36:19.112715+00:00
-- url     : https://prove2.me/theorems/4be23cb1-2203-48c3-a071-b8f7f678e20b
-- title:
--   Odd: two Fan critical Split determinant nonnegative
-- statement:
--   Determinant corollary of the paper-dimensional critical split.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L317-L324
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L317-L324

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.twoFan_criticalSplit_determinant_nonnegative {m : Nat} (D : TwoFanData m)
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (3 * m - 1)) ℝ)
    (hfactor : H = B * twoFanCoefficientMatrix D)
    (hB : IsTotallyNonnegative B) :
    0 ≤ H.det := by sorry
