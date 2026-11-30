-- Prove2me | Theorems.hex_a2.hex_24.Thm_Scott1980_Neighborhood_mem_combineIntervals
-- name    : Scott1980.Neighborhood.mem_combineIntervals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:24.834131+00:00
-- url     : https://prove2.me/theorems/a224cd44-6dcf-544b-aa8b-7442a32a09c1
-- title:
--   Neighborhood: mem combine Intervals
-- statement:
--   The Neighborhood construction uses the mem combine Intervals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L122-L126
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L122-L126

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.mem_combineIntervals {L1 L2 : List (ℚ × ℚ)} {p : ℚ × ℚ} :
    p ∈ combineIntervals L1 L2 ↔ ∃ p1 ∈ L1, ∃ p2 ∈ L2, p = (p1.1 ⊔ p2.1, p1.2 ⊓ p2.2) := by sorry
