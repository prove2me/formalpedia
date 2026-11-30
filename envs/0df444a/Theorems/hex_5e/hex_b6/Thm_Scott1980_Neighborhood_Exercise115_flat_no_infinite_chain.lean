-- Prove2me | Theorems.hex_5e.hex_b6.Thm_Scott1980_Neighborhood_Exercise115_flat_no_infinite_chain
-- name    : Scott1980.Neighborhood.Exercise115.flat_no_infinite_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:44:08.179728+00:00
-- url     : https://prove2.me/theorems/5eb618c4-7299-5852-806a-3e396e20d87a
-- title:
--   Exercise115: flat no infinite chain
-- statement:
--   **Flat has no infinite ascending chain.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L138-L141
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L138-L141

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise115.flat_no_infinite_chain : ¬ ∃ f : ℕ → flat.Element, StrictMono f := by sorry
