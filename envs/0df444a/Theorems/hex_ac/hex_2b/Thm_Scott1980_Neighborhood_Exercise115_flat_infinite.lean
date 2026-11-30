-- Prove2me | Theorems.hex_ac.hex_2b.Thm_Scott1980_Neighborhood_Exercise115_flat_infinite
-- name    : Scott1980.Neighborhood.Exercise115.flat_infinite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:03.240436+00:00
-- url     : https://prove2.me/theorems/ac2b0bbd-cd14-5a1c-8856-39c2478f1f3c
-- title:
--   Exercise115: flat infinite
-- statement:
--   `flat` is infinite: the atoms `↑{n}` are pairwise distinct.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L150-L153
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L150-L153

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise115.flat_infinite : Function.Injective (fun n => flat.principal (flat_mem_singleton n)) := by sorry
