-- Prove2me | Theorems.hex_5e.hex_fe.Thm_Scott1980_Neighborhood_primrec_splitVMinMask
-- name    : Scott1980.Neighborhood.primrec_splitVMinMask
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:33:17.77491+00:00
-- url     : https://prove2.me/theorems/5efe55b6-08c6-50bf-b755-74135245b3f4
-- title:
--   Neighborhood: primrec split VMin Mask
-- statement:
--   The Neighborhood construction uses the primrec split VMin Mask property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L231-L237
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L231-L237

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_splitVMinMask : Nat.Primrec splitVMinMask := by sorry
