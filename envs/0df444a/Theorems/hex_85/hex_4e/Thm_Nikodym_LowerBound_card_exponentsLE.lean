-- Prove2me | Theorems.hex_85.hex_4e.Thm_Nikodym_LowerBound_card_exponentsLE
-- name    : Nikodym.LowerBound.card_exponentsLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:44.168627+00:00
-- url     : https://prove2.me/theorems/854e0457-f426-50c7-9d75-5d32ba06c7ac
-- title:
--   Lower Bound: card exponents LE
-- statement:
--   Blueprint F01: there are exactly `(t + d).choose d` exponent vectors of degree at most `t`
--   in `d` variables.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L68-L77
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L68-L77

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.card_exponentsLE (d t : ℕ) : #(exponentsLE d t) = (t + d).choose d := by sorry
