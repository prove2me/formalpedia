-- Prove2me | Theorems.hex_64.hex_11.Thm_Domain_Recursive_le_pair_left
-- name    : Domain.Recursive.le_pair_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:42.264624+00:00
-- url     : https://prove2.me/theorems/6411664b-345c-5be8-8d0a-b18d0a334f5f
-- title:
--   Recursive: le pair left
-- statement:
--   `a ≤ pair a b` (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L621-L623
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L621-L623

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

theorem Domain.Recursive.le_pair_left (a b : ℕ) : a ≤ Nat.pair a b := by sorry
