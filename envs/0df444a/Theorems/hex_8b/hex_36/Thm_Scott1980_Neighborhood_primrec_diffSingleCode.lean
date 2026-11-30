-- Prove2me | Theorems.hex_8b.hex_36.Thm_Scott1980_Neighborhood_primrec_diffSingleCode
-- name    : Scott1980.Neighborhood.primrec_diffSingleCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:56.677455+00:00
-- url     : https://prove2.me/theorems/8b369992-3717-5e7f-b14a-3023f6a3c532
-- title:
--   Neighborhood: primrec diff Single Code
-- statement:
--   The Neighborhood construction uses the primrec diff Single Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L272-L275
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L272-L275

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_diffSingleCode : Nat.Primrec (fun t : ℕ => diffSingleCode t.unpair.1 t.unpair.2) := by sorry
