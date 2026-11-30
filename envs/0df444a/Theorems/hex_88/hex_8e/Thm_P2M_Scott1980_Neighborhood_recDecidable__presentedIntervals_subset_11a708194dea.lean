-- Prove2me | Theorems.hex_88.hex_8e.Thm_P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_subset_11a708194dea
-- name    : P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_subset_11a708194dea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:33.39998+00:00
-- url     : https://prove2.me/theorems/888e5d6e-d1fa-43f0-9ff4-5a3b7e5e96c8
-- title:
--   P2 M Scott1980 Neighborhood rec Decidable  presented Intervals subset 11a708194dea: P2 M Scott1980 Neighborhood rec Decidable  presented Intervals subset 11a708194dea
-- statement:
--   **Subset between `presentedIntervals`-coded sets is recursively decidable.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L453-L459
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L453-L459

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_subset_11a708194dea :
    RecDecidable₂ (fun c1 c2 =>
      presentedIntervals (decodeQPairList c1) ⊆ presentedIntervals (decodeQPairList c2)) := by sorry

alias «Scott1980».«Neighborhood».«recDecidable₂_presentedIntervals_subset» := P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_subset_11a708194dea
