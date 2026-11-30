-- Prove2me | Theorems.hex_6d.hex_a7.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_diffSingleCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffSingleCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:07.619233+00:00
-- url     : https://prove2.me/theorems/6da72bc1-2d87-5aff-85fb-3cc3ad29bd7f
-- title:
--   Neighborhood: presented Intervals decode QPair List diff Single Code
-- statement:
--   The Neighborhood construction uses the presented Intervals decode QPair List diff Single Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L288-L291
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L288-L291

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffSingleCode (accL q : ℕ) :
    presentedIntervals (decodeQPairList (diffSingleCode accL q))
      = presentedIntervals (decodeQPairList accL) \ Set.Ico (decodeRatPair q).1 (decodeRatPair q).2 := by sorry
