-- Prove2me | Theorems.hex_6c.hex_a5.Thm_Scott1980_Neighborhood_presentedIntervals_foldl_diffSingleList
-- name    : Scott1980.Neighborhood.presentedIntervals_foldl_diffSingleList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:34.581264+00:00
-- url     : https://prove2.me/theorems/6ca57095-3f12-5b03-b638-2f04c3efd3d2
-- title:
--   Neighborhood: presented Intervals foldl diff Single List
-- statement:
--   The Neighborhood construction uses the presented Intervals foldl diff Single List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L194-L202
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L194-L202

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_foldl_diffSingleList (L2 : List (ℚ × ℚ)) :
    ∀ acc : List (ℚ × ℚ),
      presentedIntervals (L2.foldl diffSingleList acc) = presentedIntervals acc \ presentedIntervals L2 := by sorry
