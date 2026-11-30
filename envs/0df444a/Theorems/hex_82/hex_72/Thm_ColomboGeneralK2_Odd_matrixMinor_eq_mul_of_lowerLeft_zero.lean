-- Prove2me | Theorems.hex_82.hex_72.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_mul_of_lowerLeft_zero
-- name    : ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_lowerLeft_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:55.719154+00:00
-- url     : https://prove2.me/theorems/82728b1e-0fe5-4587-ac15-ae4226f5dcec
-- title:
--   Odd: matrix Minor eq mul of lower Left zero
-- statement:
--   The algebraic lower-left analogue of
--   `matrixMinor_eq_mul_of_upperRight_zero`, obtained by transposing the selected
--   matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L773-L783
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L773-L783

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_eq_mul_of_lowerLeft_zero
    {r c a b : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin (a + b) ↪o Fin r) (cols : Fin (a + b) ↪o Fin c)
    (hzero : ∀ i : Fin b, ∀ j : Fin a,
      A (rows (Fin.natAdd a i)) (cols (Fin.castAdd b j)) = 0) :
    matrixMinor A rows cols =
      matrixMinor A (prefixOrderEmb rows) (prefixOrderEmb cols) *
      matrixMinor A (suffixOrderEmb rows) (suffixOrderEmb cols) := by sorry
