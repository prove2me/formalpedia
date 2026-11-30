-- Prove2me | Theorems.hex_a1.hex_bf.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_flatMap_diffAllCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_flatMap_diffAllCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:26.414899+00:00
-- url     : https://prove2.me/theorems/a1bfb73f-1569-5255-94bd-ca0258eaf39d
-- title:
--   Neighborhood: presented Intervals decode QPair List flat Map diff All Code
-- statement:
--   The Neighborhood construction uses the presented Intervals decode QPair List flat Map diff All Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L355-L363
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L355-L363

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_flatMap_diffAllCode (c1list : List ℕ) (c2 : ℕ) :
    presentedIntervals (c1list.flatMap (fun y => decodeQPairList (diffAllCode y c2)))
      = presentedIntervals (c1list.map decodeRatPair) \ presentedIntervals (decodeQPairList c2) := by sorry
