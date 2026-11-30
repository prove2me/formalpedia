-- Prove2me | Theorems.hex_58.hex_b8.Thm_Scott1980_Neighborhood_Exercise627_fst_trianglelefteq_prod
-- name    : Scott1980.Neighborhood.Exercise627.fst_trianglelefteq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:24.740613+00:00
-- url     : https://prove2.me/theorems/58b8a2e1-f6dc-4d38-98bc-e3b60f8f23a1
-- title:
--   Exercise627: fst trianglelefteq prod
-- statement:
--   **Exercise 6.27 (2).** `𝒟 ⊴ 𝒟 × ℰ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L147-L150
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise627.lean#L147-L150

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

theorem Scott1980.Neighborhood.Exercise627.fst_trianglelefteq_prod (D₀ D₁ : NeighborhoodSystem Str) :
    D₀ ⊴ prodTok D₀ D₁ := by sorry
