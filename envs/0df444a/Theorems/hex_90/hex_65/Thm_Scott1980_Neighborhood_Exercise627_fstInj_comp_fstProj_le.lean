-- Prove2me | Theorems.hex_90.hex_65.Thm_Scott1980_Neighborhood_Exercise627_fstInj_comp_fstProj_le
-- name    : Scott1980.Neighborhood.Exercise627.fstInj_comp_fstProj_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:16.340213+00:00
-- url     : https://prove2.me/theorems/906583e6-ab8e-57f2-8362-7fa88c89f587
-- title:
--   Exercise627: fst Inj comp fst Proj le
-- statement:
--   The Exercise627 construction uses the fst Inj comp fst Proj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L140-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L140-L144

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

theorem Scott1980.Neighborhood.Exercise627.fstInj_comp_fstProj_le (D₀ D₁ : NeighborhoodSystem Str) :
    (fstInj D₀ D₁).comp (fstProj D₀ D₁) ≤ idMap (prodTok D₀ D₁) := by sorry
