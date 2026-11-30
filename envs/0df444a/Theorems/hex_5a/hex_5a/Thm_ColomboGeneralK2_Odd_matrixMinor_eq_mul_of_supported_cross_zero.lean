-- Prove2me | Theorems.hex_5a.hex_5a.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_supported_cross_zero
-- name    : ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_supported_cross_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:34.402379+00:00
-- url     : https://prove2.me/theorems/5a5a72da-978a-58e6-ace5-35398878d39c
-- title:
--   Odd: matrix Minor eq mul of supported cross zero
-- statement:
--   The northeast-shadow split in its staircase form.
--
--   The selected diagonal is supported.  If the entry immediately northeast of
--   a proper cut is zero, positivity inside the column interval rules out a zero
--   on the lower side.  Monotonicity of the lower endpoints then propagates that
--   zero to the full upper-right block, so the determinant factors into minors of
--   orders `a+1` and `b+1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L114-L150
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L114-L150

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_supported_cross_zero
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin ((a + 1) + (b + 1)) ↪o Fin r)
    (cols : Fin ((a + 1) + (b + 1)) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hcross : A
      (rows (Fin.castAdd (b + 1) (Fin.last a)))
      (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by sorry
