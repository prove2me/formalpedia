-- Prove2me | Theorems.hex_56.hex_70.Thm_Scott1980_Neighborhood_primrec_splitVLeft
-- name    : Scott1980.Neighborhood.primrec_splitVLeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:33:48.596304+00:00
-- url     : https://prove2.me/theorems/5670f1ac-936a-411e-b8fc-0817d638b72b
-- title:
--   Neighborhood: primrec split VLeft
-- statement:
--   The Neighborhood construction uses the primrec split VLeft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L300-L304
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L300-L304

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_splitVLeft : Nat.Primrec splitVLeft := by sorry
