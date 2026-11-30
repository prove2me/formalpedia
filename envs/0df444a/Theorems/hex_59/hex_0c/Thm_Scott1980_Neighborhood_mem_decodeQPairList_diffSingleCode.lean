-- Prove2me | Theorems.hex_59.hex_0c.Thm_Scott1980_Neighborhood_mem_decodeQPairList_diffSingleCode
-- name    : Scott1980.Neighborhood.mem_decodeQPairList_diffSingleCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:02.162695+00:00
-- url     : https://prove2.me/theorems/590c1a1a-5f4b-5d2b-8787-0b10fecb5ca0
-- title:
--   Neighborhood: mem decode QPair List diff Single Code
-- statement:
--   The Neighborhood construction uses the mem decode QPair List diff Single Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L277-L286
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L277-L286

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.mem_decodeQPairList_diffSingleCode (accL q : ℕ) (p : ℚ × ℚ) :
    p ∈ decodeQPairList (diffSingleCode accL q) ↔ p ∈ diffSingleList (decodeQPairList accL) (decodeRatPair q) := by sorry
