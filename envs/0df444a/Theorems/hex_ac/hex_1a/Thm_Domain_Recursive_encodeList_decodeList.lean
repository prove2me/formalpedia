-- Prove2me | Theorems.hex_ac.hex_1a.Thm_Domain_Recursive_encodeList_decodeList
-- name    : Domain.Recursive.encodeList_decodeList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:59.173772+00:00
-- url     : https://prove2.me/theorems/ac1a4ac2-5b4e-496f-a8d7-bee3685f3105
-- title:
--   Recursive: encode List decode List
-- statement:
--   `encodeList ∘ decodeList = id`: every natural is the code of its decoded list.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L751-L758
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L751-L758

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

theorem Domain.Recursive.encodeList_decodeList (c : ℕ) : encodeList (decodeList c) = c := by sorry
