-- Prove2me | Theorems.hex_ba.hex_d1.Thm_Domain_Recursive_isOne_eq_one_iff
-- name    : Domain.Recursive.isOne_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:02.871473+00:00
-- url     : https://prove2.me/theorems/bad1fa5e-b90a-55d9-8f57-08b306764a35
-- title:
--   Recursive: is One eq one iff
-- statement:
--   The Recursive construction uses the is One eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L910-L911
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L910-L911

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

theorem Domain.Recursive.isOne_eq_one_iff (v : ℕ) : isOne v = 1 ↔ v = 1 := by sorry
