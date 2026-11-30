-- Prove2me | Theorems.hex_57.hex_30.Thm_Domain_Recursive_eqZero_bit
-- name    : Domain.Recursive.eqZero_bit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:05.15595+00:00
-- url     : https://prove2.me/theorems/5730b0b7-047b-5cbe-84bc-f04cb137dd3d
-- title:
--   Recursive: eq Zero bit
-- statement:
--   The `{0,1}` indicator of `a = 0`, written via truncated subtraction.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L338-L338
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L338-L338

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

theorem Domain.Recursive.eqZero_bit (a : ℕ) : 1 - a = if a = 0 then 1 else 0 := by sorry
