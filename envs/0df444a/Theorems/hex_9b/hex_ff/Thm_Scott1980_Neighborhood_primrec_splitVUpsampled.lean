-- Prove2me | Theorems.hex_9b.hex_ff.Thm_Scott1980_Neighborhood_primrec_splitVUpsampled
-- name    : Scott1980.Neighborhood.primrec_splitVUpsampled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:18.018393+00:00
-- url     : https://prove2.me/theorems/9bffa2cf-c1ef-5f2d-ae86-4561f79da04a
-- title:
--   Neighborhood: primrec split VUpsampled
-- statement:
--   The Neighborhood construction uses the primrec split VUpsampled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L272-L277
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L272-L277

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_splitVUpsampled : Nat.Primrec splitVUpsampled := by sorry
