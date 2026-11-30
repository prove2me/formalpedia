-- Prove2me | Theorems.hex_a0.hex_da.Thm_Scott1980_Neighborhood_Exercise115_flat_atom_maximal
-- name    : Scott1980.Neighborhood.Exercise115.flat_atom_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:58.308217+00:00
-- url     : https://prove2.me/theorems/a0daaecf-5741-5a3d-ab1c-e36a1c650744
-- title:
--   Exercise115: flat atom maximal
-- statement:
--   **Flat: every atom is maximal (total).**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L116-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L116-L128

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise115.flat_atom_maximal (n : ℕ) (y : flat.Element)
    (hle : flat.principal (flat_mem_singleton n) ≤ y) :
    y = flat.principal (flat_mem_singleton n) := by sorry
