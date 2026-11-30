-- Prove2me | Theorems.hex_93.hex_06.Thm_Domain_Recursive_isZero_eq_one_iff
-- name    : Domain.Recursive.isZero_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:12.145133+00:00
-- url     : https://prove2.me/theorems/93061e0f-9428-5bcb-8e5b-8f16cb1ae858
-- title:
--   Recursive: is Zero eq one iff
-- statement:
--   The Recursive construction uses the is Zero eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L929-L930
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L929-L930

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

theorem Domain.Recursive.isZero_eq_one_iff (n : ℕ) : isZero n = 1 ↔ n = 0 := by sorry
