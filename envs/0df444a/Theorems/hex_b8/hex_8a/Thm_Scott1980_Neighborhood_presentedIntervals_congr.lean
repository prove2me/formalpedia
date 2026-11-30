-- Prove2me | Theorems.hex_b8.hex_8a.Thm_Scott1980_Neighborhood_presentedIntervals_congr
-- name    : Scott1980.Neighborhood.presentedIntervals_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:45.511855+00:00
-- url     : https://prove2.me/theorems/b88ab889-e55e-5593-b77c-adac42880bbe
-- title:
--   Neighborhood: presented Intervals congr
-- statement:
--   Two lists with the same **elements** present the same set.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L114-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L114-L120

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_congr {L1 L2 : List (ℚ × ℚ)} (h : ∀ p, p ∈ L1 ↔ p ∈ L2) :
    presentedIntervals L1 = presentedIntervals L2 := by sorry
