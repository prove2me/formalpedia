-- Prove2me | Theorems.hex_58.hex_b8.Thm_Domain_Recursive_primrec_matchesBCatGLookup
-- name    : Domain.Recursive.primrec_matchesBCatGLookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:03.475273+00:00
-- url     : https://prove2.me/theorems/58b83054-d31a-5b03-a8ac-a7935d6d5806
-- title:
--   Recursive: primrec matches BCat GLookup
-- statement:
--   The Recursive construction uses the primrec matches BCat GLookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3465-L3494
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3465-L3494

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
open Scott1980.Neighborhood Exercise722

theorem Domain.Recursive.primrec_matchesBCatGLookup : Nat.Primrec matchesBCatGLookup := by sorry
