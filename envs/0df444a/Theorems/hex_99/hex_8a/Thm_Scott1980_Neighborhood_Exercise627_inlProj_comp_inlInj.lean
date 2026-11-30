-- Prove2me | Theorems.hex_99.hex_8a.Thm_Scott1980_Neighborhood_Exercise627_inlProj_comp_inlInj
-- name    : Scott1980.Neighborhood.Exercise627.inlProj_comp_inlInj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:19.896174+00:00
-- url     : https://prove2.me/theorems/998a0cc0-5ba5-564b-83bf-a6e035dece08
-- title:
--   Exercise627: inl Proj comp inl Inj
-- statement:
--   The Exercise627 construction uses the inl Proj comp inl Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L305-L315
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L305-L315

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
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise627.inlProj_comp_inlInj :
    (inlProj (D₀ := D₀) (D₁ := D₁) (h₀ := h₀) (h₁ := h₁)).comp inlInj = idMap D₀ := by sorry
