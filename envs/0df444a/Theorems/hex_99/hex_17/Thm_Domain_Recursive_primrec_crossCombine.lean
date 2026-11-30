-- Prove2me | Theorems.hex_99.hex_17.Thm_Domain_Recursive_primrec_crossCombine
-- name    : Domain.Recursive.primrec_crossCombine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:38.891006+00:00
-- url     : https://prove2.me/theorems/9917a0b7-2224-522c-86c7-d55898a62570
-- title:
--   Recursive: primrec cross Combine
-- statement:
--   The Recursive construction uses the primrec cross Combine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L159-L162
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L159-L162

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_crossCombine {bop : ℕ → ℕ} (hbop : Nat.Primrec bop) :
    Nat.Primrec (fun t => crossCombine bop t.unpair.1 t.unpair.2) := by sorry
