-- Prove2me | Theorems.hex_85.hex_4d.Thm_PascalMinusOne_ofDigits_le_pow_length_pred_of_sum_eq_one
-- name    : PascalMinusOne.ofDigits_le_pow_length_pred_of_sum_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T00:19:41.208355+00:00
-- url     : https://prove2.me/theorems/854d22e5-afce-5625-8ede-476dc2e710e4
-- title:
--   Pascal Minus One: of Digits le pow length pred of sum eq one
-- statement:
--   A little-endian natural digit list with total digit mass one is bounded by
--   its highest available place value.
--
--   Source: https://github.com/jfairfaxball-348/pascal-minus-one/blob/5f20593464d86ef8c3c34e1c00d84f8a48c0457e/PascalMinusOne/MinusOne.lean#L917-L953
-- source:
--   https://github.com/jfairfaxball-348/pascal-minus-one/blob/5f20593464d86ef8c3c34e1c00d84f8a48c0457e/PascalMinusOne/MinusOne.lean#L917-L953

import Definitions.hex_13.hex_04.Def_PascalMinusOne_Basic
import Definitions.hex_93.hex_40.Def_PascalMinusOne_Digits
import Definitions.hex_06.hex_f6.Def_PascalMinusOne_Kummer
import Definitions.hex_9e.hex_87.Def_PascalMinusOne_SignedTokens
import Mathlib.Data.Nat.Digits.Div
import Mathlib.Data.List.GetD
import Definitions.hex_e1.hex_41.Def_PascalMinusOne_MinusOne
set_option autoImplicit true
open PascalMinusOne

theorem PascalMinusOne.ofDigits_le_pow_length_pred_of_sum_eq_one {p : ℕ} (hp : 0 < p) :
    ∀ L : List ℕ, L.sum = 1 →
      Nat.ofDigits p L ≤ p ^ (L.length - 1) := by sorry
