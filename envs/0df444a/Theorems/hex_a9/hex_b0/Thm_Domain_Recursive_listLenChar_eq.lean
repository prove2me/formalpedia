-- Prove2me | Theorems.hex_a9.hex_b0.Thm_Domain_Recursive_listLenChar_eq
-- name    : Domain.Recursive.listLenChar_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:08.217024+00:00
-- url     : https://prove2.me/theorems/a9b01bfb-7a9c-58e7-9d3f-922abadbeab0
-- title:
--   Recursive: list Len Char eq
-- statement:
--   The Recursive construction uses the list Len Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2423-L2434
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2423-L2434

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

theorem Domain.Recursive.listLenChar_eq (c : ℕ) : listLenChar c = (decodeList c).length := by sorry
