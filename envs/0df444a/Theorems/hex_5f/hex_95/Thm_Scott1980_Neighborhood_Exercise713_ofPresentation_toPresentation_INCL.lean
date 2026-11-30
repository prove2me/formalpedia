-- Prove2me | Theorems.hex_5f.hex_95.Thm_Scott1980_Neighborhood_Exercise713_ofPresentation_toPresentation_INCL
-- name    : Scott1980.Neighborhood.Exercise713.ofPresentation_toPresentation_INCL
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:40.576205+00:00
-- url     : https://prove2.me/theorems/5f9589dd-9045-55da-84b3-f27ae1923018
-- title:
--   Exercise713: of Presentation to Presentation INCL
-- statement:
--   **Round-trip A.** Starting from an abstract `InclStructure I`, building the hint system and its
--   presentation, then reading off the integer inclusion relation recovers `I.INCL` exactly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L290-L293
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L290-L293

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise713.ofPresentation_toPresentation_INCL (I : InclStructure) (n m : ℕ) :
    (ofPresentation I.toPresentation).INCL n m ↔ I.INCL n m := by sorry
