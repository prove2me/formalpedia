-- Prove2me | Theorems.hex_8a.hex_5e.Thm_Scott1980_Neighborhood_Example14_neighborhoodSystem_elem11_maximal
-- name    : Scott1980.Neighborhood.Example14.neighborhoodSystem.elem11_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:37:01.431121+00:00
-- url     : https://prove2.me/theorems/8a5eded7-66be-59ba-b4f8-0f25c185ca11
-- title:
--   neighborhood System: elem11 maximal
-- statement:
--   The neighborhood System construction uses the elem11 maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L859-L860
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example14.lean#L859-L860

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_29.hex_6e.Def_Scott1980_Neighborhood_Example14
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example14
open Scott1980.Neighborhood.Example14.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example14.neighborhoodSystem.elem11_maximal (x : neighborhoodSystem.Element) (h : elem11 ≤ x) : x = elem11 := by sorry
