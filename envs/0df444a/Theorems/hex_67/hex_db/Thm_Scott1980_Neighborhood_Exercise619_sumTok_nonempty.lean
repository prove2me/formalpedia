-- Prove2me | Theorems.hex_67.hex_db.Thm_Scott1980_Neighborhood_Exercise619_sumTok_nonempty
-- name    : Scott1980.Neighborhood.Exercise619.sumTok_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:41:45.484409+00:00
-- url     : https://prove2.me/theorems/67db75df-9e83-5e37-bcef-9135d5edbb96
-- title:
--   Exercise619: sum Tok nonempty
-- statement:
--   The concrete sum is again `∅`-free (an object of Scott's category).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L167-L168
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L167-L168

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.sumTok_nonempty : ∀ W, (sumTok D₀ D₁ h₀ h₁).mem W → W.Nonempty := by sorry
