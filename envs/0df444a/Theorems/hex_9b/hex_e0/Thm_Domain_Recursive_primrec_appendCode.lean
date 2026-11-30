-- Prove2me | Theorems.hex_9b.hex_e0.Thm_Domain_Recursive_primrec_appendCode
-- name    : Domain.Recursive.primrec_appendCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:10.625852+00:00
-- url     : https://prove2.me/theorems/9be0b5f2-2e40-5fe7-82bd-b5c4345e2efd
-- title:
--   Recursive: primrec append Code
-- statement:
--   The Recursive construction uses the primrec append Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L46-L48
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RecursiveCross.lean#L46-L48

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.primrec_appendCode : Nat.Primrec (fun t => appendCode t.unpair.1 t.unpair.2) := by sorry
