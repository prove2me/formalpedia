-- Prove2me | Theorems.hex_6d.hex_b2.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_supported_subdiag_zero
-- name    : ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_supported_subdiag_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:38.558923+00:00
-- url     : https://prove2.me/theorems/6db2c5f4-7c16-4700-99a5-3ae9b7559244
-- title:
--   Odd: matrix Minor eq mul of supported subdiag zero
-- statement:
--   A supported selected subdiagonal zero propagates to the complete
--   lower-left block and yields a sign-free factorization.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L787-L823
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L787-L823

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_supported_subdiag_zero
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin ((a + 1) + (b + 1)) ↪o Fin r)
    (cols : Fin ((a + 1) + (b + 1)) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hcross : A
      (rows (Fin.natAdd (a + 1) (0 : Fin (b + 1))))
      (cols (Fin.castAdd (b + 1) (Fin.last a))) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by sorry
