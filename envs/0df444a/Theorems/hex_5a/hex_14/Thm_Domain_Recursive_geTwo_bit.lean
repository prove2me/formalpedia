-- Prove2me | Theorems.hex_5a.hex_14.Thm_Domain_Recursive_geTwo_bit
-- name    : Domain.Recursive.geTwo_bit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:55.363559+00:00
-- url     : https://prove2.me/theorems/5a148eaf-5453-532f-9852-dfe7a0d37a6d
-- title:
--   Recursive: ge Two bit
-- statement:
--   The `{0,1}` indicator of `2 ≤ a`, written via truncated subtraction.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L335-L335
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L335-L335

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

theorem Domain.Recursive.geTwo_bit (a : ℕ) : 1 - (2 - a) = if 2 ≤ a then 1 else 0 := by sorry
