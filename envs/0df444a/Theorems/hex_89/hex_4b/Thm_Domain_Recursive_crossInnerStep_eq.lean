-- Prove2me | Theorems.hex_89.hex_4b.Thm_Domain_Recursive_crossInnerStep_eq
-- name    : Domain.Recursive.crossInnerStep_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:25.625448+00:00
-- url     : https://prove2.me/theorems/894bed20-f701-59bf-b6c6-fce5b35395a7
-- title:
--   Recursive: cross Inner Step eq
-- statement:
--   The Recursive construction uses the cross Inner Step eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L102-L104
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L102-L104

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.crossInnerStep_eq (bop : ℕ → ℕ) (y acc x : ℕ) :
    crossInnerStep bop (Nat.pair y (Nat.pair acc x)) = Nat.pair (bop (Nat.pair x y)) acc + 1 := by sorry
