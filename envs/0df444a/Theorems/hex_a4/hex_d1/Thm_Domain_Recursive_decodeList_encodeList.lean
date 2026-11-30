-- Prove2me | Theorems.hex_a4.hex_d1.Thm_Domain_Recursive_decodeList_encodeList
-- name    : Domain.Recursive.decodeList_encodeList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:30.720154+00:00
-- url     : https://prove2.me/theorems/a4d1667a-24aa-5add-a296-82947f667e2d
-- title:
--   Recursive: decode List encode List
-- statement:
--   `decodeList ∘ encodeList = id` (the round-trip the other way from `encodeList_decodeList`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1164-L1167
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1164-L1167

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

theorem Domain.Recursive.decodeList_encodeList : ∀ l : List ℕ, decodeList (encodeList l) = l
  := by sorry
