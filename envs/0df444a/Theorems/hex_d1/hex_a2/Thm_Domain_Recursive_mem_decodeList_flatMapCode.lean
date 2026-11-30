-- Prove2me | Theorems.hex_d1.hex_a2.Thm_Domain_Recursive_mem_decodeList_flatMapCode
-- name    : Domain.Recursive.mem_decodeList_flatMapCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:03.403227+00:00
-- url     : https://prove2.me/theorems/d1a2d26e-4689-5ee5-a645-e29204007287
-- title:
--   Recursive: mem decode List flat Map Code
-- statement:
--   The Recursive construction uses the mem decode List flat Map Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L252-L256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L252-L256

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.mem_decodeList_flatMapCode {f : ℕ → ℕ} (x c z : ℕ) :
    z ∈ decodeList (flatMapCode f x c) ↔ ∃ y ∈ decodeList c, z ∈ decodeList (f (Nat.pair x y)) := by sorry
