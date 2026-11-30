-- Prove2me | Theorems.hex_b5.hex_06.Thm_Scott1980_Neighborhood_Exercise419_liftC_strElem
-- name    : Scott1980.Neighborhood.Exercise419.liftC_strElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:48:57.12213+00:00
-- url     : https://prove2.me/theorems/b506951f-da9c-54f9-a6c1-3dfec252f123
-- title:
--   Exercise419: lift C str Elem
-- statement:
--   `liftC` on a total element: `f(σ) = singVal σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L189-L207
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L189-L207

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise419.liftC_strElem (V : NeighborhoodSystem β) (coneVal singVal : Str → V.Element)
    (hcone : ∀ {σ τ : Str}, σ <+: τ → coneVal σ ≤ coneVal τ)
    (hsing : ∀ {σ τ : Str}, σ <+: τ → coneVal σ ≤ singVal τ) (σ : Str) :
    (liftC V coneVal singVal hcone hsing).toElementMap (strElem σ) = singVal σ := by sorry
