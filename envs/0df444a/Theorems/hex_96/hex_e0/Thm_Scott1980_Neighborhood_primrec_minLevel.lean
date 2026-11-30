-- Prove2me | Theorems.hex_96.hex_e0.Thm_Scott1980_Neighborhood_primrec_minLevel
-- name    : Scott1980.Neighborhood.primrec_minLevel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:59.683447+00:00
-- url     : https://prove2.me/theorems/96e063d3-0bed-5275-94eb-327f34012a01
-- title:
--   Neighborhood: primrec min Level
-- statement:
--   The Neighborhood construction uses the primrec min Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L141-L170
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L141-L170

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_minLevel : Nat.Primrec (fun t => minLevel t.unpair.1 t.unpair.2) := by sorry
