-- Prove2me | Theorems.hex_5f.hex_b7.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_diffAllCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffAllCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:17.462132+00:00
-- url     : https://prove2.me/theorems/5fb7fb57-912c-534f-890d-f9923545ab36
-- title:
--   Neighborhood: presented Intervals decode QPair List diff All Code
-- statement:
--   The Neighborhood construction uses the presented Intervals decode QPair List diff All Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L328-L335
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L328-L335

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_diffAllCode (pc L2 : ℕ) :
    presentedIntervals (decodeQPairList (diffAllCode pc L2))
      = Set.Ico (decodeRatPair pc).1 (decodeRatPair pc).2 \ presentedIntervals (decodeQPairList L2) := by sorry
