-- Prove2me | Theorems.hex_bd.hex_57.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_foldl_diffAllStep
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_foldl_diffAllStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:14.660365+00:00
-- url     : https://prove2.me/theorems/bd57fb9b-bee2-5672-8c68-364f41ceae70
-- title:
--   Neighborhood: presented Intervals decode QPair List foldl diff All Step
-- statement:
--   The Neighborhood construction uses the presented Intervals decode QPair List foldl diff All Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L316-L326
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L316-L326

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_foldl_diffAllStep (L2list : List ℕ) :
    ∀ acc : ℕ, presentedIntervals (decodeQPairList
        (List.foldl (fun acc x => diffAllStep (Nat.pair x (Nat.pair acc 0))) acc L2list))
      = presentedIntervals (decodeQPairList acc) \ presentedIntervals (L2list.map decodeRatPair) := by sorry
