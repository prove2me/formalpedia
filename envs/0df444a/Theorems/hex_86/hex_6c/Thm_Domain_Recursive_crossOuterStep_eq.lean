-- Prove2me | Theorems.hex_86.hex_6c.Thm_Domain_Recursive_crossOuterStep_eq
-- name    : Domain.Recursive.crossOuterStep_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:44.643501+00:00
-- url     : https://prove2.me/theorems/866c7806-311c-5f02-b2f8-f498e433953c
-- title:
--   Recursive: cross Outer Step eq
-- statement:
--   The Recursive construction uses the cross Outer Step eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L164-L166
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L164-L166

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.crossOuterStep_eq (bop : ℕ → ℕ) (x acc c2 : ℕ) :
    crossOuterStep bop (Nat.pair x (Nat.pair acc c2)) = appendCode (crossInner bop x c2) acc := by sorry
