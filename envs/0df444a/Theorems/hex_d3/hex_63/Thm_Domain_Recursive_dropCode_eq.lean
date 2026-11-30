-- Prove2me | Theorems.hex_d3.hex_63.Thm_Domain_Recursive_dropCode_eq
-- name    : Domain.Recursive.dropCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:43.510132+00:00
-- url     : https://prove2.me/theorems/d3635cfc-db24-5078-bcd9-2e850e9f04c3
-- title:
--   Recursive: drop Code eq
-- statement:
--   The Recursive construction uses the drop Code eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2799-L2818
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2799-L2818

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

theorem Domain.Recursive.dropCode_eq (n c : ℕ) :
    decodeList (dropCode n c) = (decodeList c).drop n := by sorry
