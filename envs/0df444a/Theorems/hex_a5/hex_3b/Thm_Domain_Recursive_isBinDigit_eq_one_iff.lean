-- Prove2me | Theorems.hex_a5.hex_3b.Thm_Domain_Recursive_isBinDigit_eq_one_iff
-- name    : Domain.Recursive.isBinDigit_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:58:12.208044+00:00
-- url     : https://prove2.me/theorems/a53b05c7-ce84-56e2-b9a0-a9c8554594c6
-- title:
--   Recursive: is Bin Digit eq one iff
-- statement:
--   The Recursive construction uses the is Bin Digit eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1773-L1775
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1773-L1775

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.isBinDigit_eq_one_iff (n : ℕ) : isBinDigit n = 1 ↔ n = 0 ∨ n = 1 := by sorry
