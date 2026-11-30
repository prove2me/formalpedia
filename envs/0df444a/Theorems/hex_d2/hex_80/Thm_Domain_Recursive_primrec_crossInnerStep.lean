-- Prove2me | Theorems.hex_d2.hex_80.Thm_Domain_Recursive_primrec_crossInnerStep
-- name    : Domain.Recursive.primrec_crossInnerStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:10:16.16837+00:00
-- url     : https://prove2.me/theorems/d280b8aa-a9b5-5d62-9bab-33b27427cdf3
-- title:
--   Recursive: primrec cross Inner Step
-- statement:
--   The Recursive construction uses the primrec cross Inner Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L85-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L85-L92

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_crossInnerStep {bop : ℕ → ℕ} (hbop : Nat.Primrec bop) :
    Nat.Primrec (crossInnerStep bop) := by sorry
