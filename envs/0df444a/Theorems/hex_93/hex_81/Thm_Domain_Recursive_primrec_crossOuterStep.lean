-- Prove2me | Theorems.hex_93.hex_81.Thm_Domain_Recursive_primrec_crossOuterStep
-- name    : Domain.Recursive.primrec_crossOuterStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:30.973987+00:00
-- url     : https://prove2.me/theorems/9381f378-f468-5aec-bf41-d4af20afe178
-- title:
--   Recursive: primrec cross Outer Step
-- statement:
--   The Recursive construction uses the primrec cross Outer Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L140-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L140-L152

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_crossOuterStep {bop : ℕ → ℕ} (hbop : Nat.Primrec bop) :
    Nat.Primrec (crossOuterStep bop) := by sorry
