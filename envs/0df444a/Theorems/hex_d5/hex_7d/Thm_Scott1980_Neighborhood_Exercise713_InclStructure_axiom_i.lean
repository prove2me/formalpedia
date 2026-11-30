-- Prove2me | Theorems.hex_d5.hex_7d.Thm_Scott1980_Neighborhood_Exercise713_InclStructure_axiom_i
-- name    : Scott1980.Neighborhood.Exercise713.InclStructure.axiom_i
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:19.013961+00:00
-- url     : https://prove2.me/theorems/d57d85e1-78f4-521c-b4db-d54cc3ef4a51
-- title:
--   Incl Structure: axiom i
-- statement:
--   **Axiom (i).** `INCL` is reflexive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L113-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L113-L113

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)

theorem Scott1980.Neighborhood.Exercise713.InclStructure.axiom_i (n : ℕ) : I.INCL n n := by sorry
