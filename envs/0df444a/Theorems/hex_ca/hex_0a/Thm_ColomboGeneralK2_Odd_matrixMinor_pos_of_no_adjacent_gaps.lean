-- Prove2me | Theorems.hex_ca.hex_0a.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_no_adjacent_gaps
-- name    : ColomboGeneralK2.Odd.matrixMinor_pos_of_no_adjacent_gaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:07.627132+00:00
-- url     : https://prove2.me/theorems/ca0a81b3-7e3a-50b2-8148-3b844d0f375e
-- title:
--   Odd: matrix Minor pos of no adjacent gaps
-- statement:
--   The dispersion-zero leaf of staircase promotion closes using only the
--   stated supported-solid-minor hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1196-L1208
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1196-L1208

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_pos_of_no_adjacent_gaps
    {r c k : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S)
    (rows : Fin (k + 1) ↪o Fin r) (cols : Fin (k + 1) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hrows : ¬ HasAdjacentGap rows) (hcols : ¬ HasAdjacentGap cols) :
    0 < matrixMinor A rows cols := by sorry
