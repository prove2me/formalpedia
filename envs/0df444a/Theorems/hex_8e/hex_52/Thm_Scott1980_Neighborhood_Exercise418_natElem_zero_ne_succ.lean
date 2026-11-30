-- Prove2me | Theorems.hex_8e.hex_52.Thm_Scott1980_Neighborhood_Exercise418_natElem_zero_ne_succ
-- name    : Scott1980.Neighborhood.Exercise418.natElem_zero_ne_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:04:00.807658+00:00
-- url     : https://prove2.me/theorems/8e525a67-4200-4c8f-8c41-85cad4d9e87c
-- title:
--   Exercise418: nat Elem zero ne succ
-- statement:
--   **Exercise 4.18 (Scott 1981, PRG-19).** `0̂` is not a numeral successor.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L102-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise418.lean#L102-L103

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_5f.hex_ce.Def_Scott1980_Neighborhood_Exercise418
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise418
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap Example43

theorem Scott1980.Neighborhood.Exercise418.natElem_zero_ne_succ (k : ℕ) : natElem 0 ≠ natElem (k + 1) := by sorry
