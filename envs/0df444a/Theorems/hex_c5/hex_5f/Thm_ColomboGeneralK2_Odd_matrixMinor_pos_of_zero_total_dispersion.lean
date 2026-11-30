-- Prove2me | Theorems.hex_c5.hex_5f.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_zero_total_dispersion
-- name    : ColomboGeneralK2.Odd.matrixMinor_pos_of_zero_total_dispersion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:30:36.225898+00:00
-- url     : https://prove2.me/theorems/c55f1ca5-47c6-5d21-b273-484d9a0b5d14
-- title:
--   Odd: matrix Minor pos of zero total dispersion
-- statement:
--   The zero leaf stated directly in the strict inner-induction measure.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1211-L1222
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1211-L1222

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_pos_of_zero_total_dispersion
    {r c k : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S)
    (rows : Fin (k + 1) ↪o Fin r) (cols : Fin (k + 1) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hdisp : embeddingDispersion rows + embeddingDispersion cols = 0) :
    0 < matrixMinor A rows cols := by sorry
