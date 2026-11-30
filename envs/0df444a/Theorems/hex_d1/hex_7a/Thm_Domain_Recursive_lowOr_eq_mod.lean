-- Prove2me | Theorems.hex_d1.hex_7a.Thm_Domain_Recursive_lowOr_eq_mod
-- name    : Domain.Recursive.lowOr_eq_mod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:47:05.3964+00:00
-- url     : https://prove2.me/theorems/d17a1857-b31c-51c7-96cc-87ed27d372d6
-- title:
--   Recursive: low Or eq mod
-- statement:
--   `lowOr x y = (x ||| y) % 2`: both sides depend only on the low bits `x % 2`, `y % 2`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1461-L1479
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1461-L1479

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

theorem Domain.Recursive.lowOr_eq_mod (x y : ℕ) : lowOr x y = (x ||| y) % 2 := by sorry
