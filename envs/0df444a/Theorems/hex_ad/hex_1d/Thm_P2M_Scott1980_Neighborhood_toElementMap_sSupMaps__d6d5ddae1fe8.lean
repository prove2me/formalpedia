-- Prove2me | Theorems.hex_ad.hex_1d.Thm_P2M_Scott1980_Neighborhood_toElementMap_sSupMaps__d6d5ddae1fe8
-- name    : P2M_Scott1980_Neighborhood_toElementMap_sSupMaps__d6d5ddae1fe8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:51:56.896648+00:00
-- url     : https://prove2.me/theorems/ad1d6348-f3c0-5e89-bb7f-26ddee00a087
-- title:
--   P2 M Scott1980 Neighborhood to Element Map s Sup Maps  d6d5ddae1fe8: P2 M Scott1980 Neighborhood to Element Map s Sup Maps  d6d5ddae1fe8
-- statement:
--   **Theorem 3.13(iii) (Scott 1981, PRG-19).** When `F` is bounded, `(⊔F)(x) = ⊔{f(x) ∣ f ∈ F}`
--   (stated with the boundedness hypothesis in Scott's `MapsBounded` form).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L548-L552
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L548-L552

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem P2M_Scott1980_Neighborhood_toElementMap_sSupMaps__d6d5ddae1fe8 {F : Set (ApproximableMap V₀ V₁)} (hF : MapsBounded F) (x : V₀.Element) :
    (sSupMaps F (mapsBounded_iff_pointwiseBounded.mp hF)).toElementMap x =
      V₁.sSup (Set.image (fun f => f.toElementMap x) F)
        (mapsBounded_iff_pointwiseBounded.mp hF x) := by sorry

alias «Scott1980».«Neighborhood».«toElementMap_sSupMaps'» := P2M_Scott1980_Neighborhood_toElementMap_sSupMaps__d6d5ddae1fe8
