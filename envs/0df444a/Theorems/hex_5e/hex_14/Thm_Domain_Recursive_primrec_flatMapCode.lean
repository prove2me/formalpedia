-- Prove2me | Theorems.hex_5e.hex_14.Thm_Domain_Recursive_primrec_flatMapCode
-- name    : Domain.Recursive.primrec_flatMapCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:27.616753+00:00
-- url     : https://prove2.me/theorems/5e14f7fa-2b6b-5bde-8473-ddcd7a156aad
-- title:
--   Recursive: primrec flat Map Code
-- statement:
--   The Recursive construction uses the primrec flat Map Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L223-L226
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L223-L226

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_flatMapCode {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    Nat.Primrec (fun t => flatMapCode f t.unpair.1 t.unpair.2) := by sorry
