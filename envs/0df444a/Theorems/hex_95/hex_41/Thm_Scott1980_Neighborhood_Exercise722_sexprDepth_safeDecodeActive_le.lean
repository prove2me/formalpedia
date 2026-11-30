-- Prove2me | Theorems.hex_95.hex_41.Thm_Scott1980_Neighborhood_Exercise722_sexprDepth_safeDecodeActive_le
-- name    : Scott1980.Neighborhood.Exercise722.sexprDepth_safeDecodeActive_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:26.690491+00:00
-- url     : https://prove2.me/theorems/95416835-7253-4f46-ac25-1b71c08e2562
-- title:
--   Exercise722: sexpr Depth safe Decode Active le
-- statement:
--   The Exercise722 construction uses the sexpr Depth safe Decode Active le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L839-L855
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L839-L855

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.sexprDepth_safeDecodeActive_le (n : ℕ) : sexprDepth (safeDecodeActive n) ≤ n.unpair.2 + 1 := by sorry
