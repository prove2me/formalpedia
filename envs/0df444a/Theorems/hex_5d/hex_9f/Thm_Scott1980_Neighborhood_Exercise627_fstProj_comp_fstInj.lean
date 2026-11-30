-- Prove2me | Theorems.hex_5d.hex_9f.Thm_Scott1980_Neighborhood_Exercise627_fstProj_comp_fstInj
-- name    : Scott1980.Neighborhood.Exercise627.fstProj_comp_fstInj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:07.572978+00:00
-- url     : https://prove2.me/theorems/5d9fd858-9eae-5aba-82f1-c91a4069be3c
-- title:
--   Exercise627: fst Proj comp fst Inj
-- statement:
--   The Exercise627 construction uses the fst Proj comp fst Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L126-L138
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L126-L138

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_1c.hex_af.Def_Scott1980_Neighborhood_Exercise627
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise627
variable {D₀ D₁ : NeighborhoodSystem Str}

theorem Scott1980.Neighborhood.Exercise627.fstProj_comp_fstInj (D₀ D₁ : NeighborhoodSystem Str) :
    (fstProj D₀ D₁).comp (fstInj D₀ D₁) = idMap D₀ := by sorry
