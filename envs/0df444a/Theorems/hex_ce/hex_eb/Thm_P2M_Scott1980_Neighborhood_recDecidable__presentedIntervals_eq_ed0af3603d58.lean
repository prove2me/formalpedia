-- Prove2me | Theorems.hex_ce.hex_eb.Thm_P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_eq_ed0af3603d58
-- name    : P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_eq_ed0af3603d58
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:51.604644+00:00
-- url     : https://prove2.me/theorems/ceeb1a0e-5b5e-5b70-bfbd-35b4768f6246
-- title:
--   P2 M Scott1980 Neighborhood rec Decidable  presented Intervals eq ed0af3603d58: P2 M Scott1980 Neighborhood rec Decidable  presented Intervals eq ed0af3603d58
-- statement:
--   **Equality between `presentedIntervals`-coded sets is recursively decidable**, from
--   `recDecidable₂_presentedIntervals_subset` in both directions (`Set.Subset.antisymm_iff`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L463-L469
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L463-L469

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_eq_ed0af3603d58 :
    RecDecidable₂ (fun c1 c2 =>
      presentedIntervals (decodeQPairList c1) = presentedIntervals (decodeQPairList c2)) := by sorry

alias «Scott1980».«Neighborhood».«recDecidable₂_presentedIntervals_eq» := P2M_Scott1980_Neighborhood_recDecidable__presentedIntervals_eq_ed0af3603d58
