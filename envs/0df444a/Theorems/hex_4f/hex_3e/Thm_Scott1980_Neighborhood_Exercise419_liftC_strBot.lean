-- Prove2me | Theorems.hex_4f.hex_3e.Thm_Scott1980_Neighborhood_Exercise419_liftC_strBot
-- name    : Scott1980.Neighborhood.Exercise419.liftC_strBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:48:07.406591+00:00
-- url     : https://prove2.me/theorems/4f3ebbb6-7521-57de-a242-88741e96ba49
-- title:
--   Exercise419: lift C str Bot
-- statement:
--   `liftC` on a partial element: `f(σ⊥) = coneVal σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L173-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L173-L186

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise419.liftC_strBot (V : NeighborhoodSystem β) (coneVal singVal : Str → V.Element)
    (hcone : ∀ {σ τ : Str}, σ <+: τ → coneVal σ ≤ coneVal τ)
    (hsing : ∀ {σ τ : Str}, σ <+: τ → coneVal σ ≤ singVal τ) (σ : Str) :
    (liftC V coneVal singVal hcone hsing).toElementMap (strBot σ) = coneVal σ := by sorry
