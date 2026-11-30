-- Prove2me | Theorems.hex_98.hex_6a.Thm_Scott1980_Neighborhood_Example13_neighborhoodSystem_elemTwo_maximal
-- name    : Scott1980.Neighborhood.Example13.neighborhoodSystem.elemTwo_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:03.392947+00:00
-- url     : https://prove2.me/theorems/986ae8a3-b488-59b0-b270-ff3338c14e8b
-- title:
--   neighborhood System: elem Two maximal
-- statement:
--   The neighborhood System construction uses the elem Two maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example13.lean#L303-L313
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example13.lean#L303-L313

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ef.hex_f2.Def_Scott1980_Neighborhood_Example13
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example13
open Scott1980.Neighborhood.Example13.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example13.neighborhoodSystem.elemTwo_maximal (x : neighborhoodSystem.Element) (h : elemTwo ≤ x) : x = elemTwo := by sorry
