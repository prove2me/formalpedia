-- Prove2me | Theorems.hex_c6.hex_bb.Thm_Domain_Recursive_mem_decodeList_crossCombine
-- name    : Domain.Recursive.mem_decodeList_crossCombine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:45.236728+00:00
-- url     : https://prove2.me/theorems/c6bb1a9a-7de2-58fd-af5a-a5ebf6a81509
-- title:
--   Recursive: mem decode List cross Combine
-- statement:
--   The Recursive construction uses the mem decode List cross Combine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L189-L194
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L189-L194

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.mem_decodeList_crossCombine {bop : ℕ → ℕ} (c1 c2 z : ℕ) :
    z ∈ decodeList (crossCombine bop c1 c2) ↔
      ∃ x ∈ decodeList c1, ∃ y ∈ decodeList c2, z = bop (Nat.pair x y) := by sorry
