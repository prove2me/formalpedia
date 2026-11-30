-- Prove2me | Theorems.hex_d4.hex_c6.Thm_Domain_Recursive_encodeList_take_le
-- name    : Domain.Recursive.encodeList_take_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:35.29723+00:00
-- url     : https://prove2.me/theorems/d4c65ee3-2e3d-5a8b-8d83-80acc4bae87f
-- title:
--   Recursive: encode List take le
-- statement:
--   Taking a prefix never increases the Gödel code (`Nat.pair`'s monotonicity in the second
--   argument, chained through `encodeList`'s recursive `pair`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2822-L2832
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2822-L2832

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

theorem Domain.Recursive.encodeList_take_le (l : List ℕ) : ∀ n, encodeList (l.take n) ≤ encodeList l := by sorry
