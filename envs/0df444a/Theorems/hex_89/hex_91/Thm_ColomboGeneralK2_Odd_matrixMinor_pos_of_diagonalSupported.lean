-- Prove2me | Theorems.hex_89.hex_91.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_diagonalSupported
-- name    : ColomboGeneralK2.Odd.matrixMinor_pos_of_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:48.170079+00:00
-- url     : https://prove2.me/theorems/89912d72-ac29-5a02-904f-123ace86cdb4
-- title:
--   Odd: matrix Minor pos of diagonal Supported
-- statement:
--   Every supported naturally ordered minor is strictly positive when all
--   supported solid minors are positive.
--
--   The outer strong induction is on minor order.  At fixed positive order, the
--   inner strong induction is on total row-plus-column dispersion.  Northeast or
--   southwest support zeros factor the target into two strictly lower-order
--   supported minors.  Otherwise a column gap, or symmetrically a row gap, is
--   closed by the subtraction-free natural Pluecker relation; its two same-order
--   large minors have strictly smaller dispersion.  Dispersion zero is exactly
--   the solid-minor hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1237-L1307
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1237-L1307

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_pos_of_diagonalSupported
    {r c k : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols) :
    0 < matrixMinor A rows cols := by sorry
