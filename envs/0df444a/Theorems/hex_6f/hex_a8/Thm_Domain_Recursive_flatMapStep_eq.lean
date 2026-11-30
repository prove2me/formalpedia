-- Prove2me | Theorems.hex_6f.hex_a8.Thm_Domain_Recursive_flatMapStep_eq
-- name    : Domain.Recursive.flatMapStep_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:57.780221+00:00
-- url     : https://prove2.me/theorems/6fa8289f-63a0-544e-986f-b8bbf69c3dbc
-- title:
--   Recursive: flat Map Step eq
-- statement:
--   The Recursive construction uses the flat Map Step eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L228-L230
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L228-L230

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.flatMapStep_eq (f : ℕ → ℕ) (y acc x : ℕ) :
    flatMapStep f (Nat.pair y (Nat.pair acc x)) = appendCode (f (Nat.pair x y)) acc := by sorry
