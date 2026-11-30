-- Prove2me | Theorems.hex_c9.hex_6c.Thm_Scott1980_Neighborhood_isPeriodicMask_le_one
-- name    : Scott1980.Neighborhood.isPeriodicMask_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:09.843207+00:00
-- url     : https://prove2.me/theorems/c96ce56b-6a6d-5e11-9092-67dd5beab213
-- title:
--   Neighborhood: is Periodic Mask le one
-- statement:
--   The Neighborhood construction uses the is Periodic Mask le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L92-L92
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L92-L92

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.isPeriodicMask_le_one (k j m : ℕ) : isPeriodicMask k j m ≤ 1 := by sorry
