-- Prove2me | Theorems.hex_5d.hex_92.Thm_Scott1980_Neighborhood_Exercise713_InclStructure_axiom_ii
-- name    : Scott1980.Neighborhood.Exercise713.InclStructure.axiom_ii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:23.395806+00:00
-- url     : https://prove2.me/theorems/5d921df1-c10b-5fbe-9f38-34e7c315533f
-- title:
--   Incl Structure: axiom ii
-- statement:
--   **Axiom (ii).** `INCL` is transitive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L116-L116
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L116-L116

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)

theorem Scott1980.Neighborhood.Exercise713.InclStructure.axiom_ii {n m k : ℕ} (h1 : I.INCL n m) (h2 : I.INCL m k) : I.INCL n k := by sorry
