-- Prove2me | Theorems.hex_9c.hex_e5.Thm_Scott1980_Neighborhood_prodMap_comp
-- name    : Scott1980.Neighborhood.prodMap_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:45:37.323338+00:00
-- url     : https://prove2.me/theorems/9ce53fba-3e12-5f1c-b3bc-ff7d707e5a4b
-- title:
--   Neighborhood: prod Map comp
-- statement:
--   **Exercise 3.20 (Scott 1981, PRG-19).** `×` preserves composition:
--   `(f' ∘ f) × (g' ∘ g) = (f' × g') ∘ (f × g)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean#L68-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise319.lean#L68-L75

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
variable {V₀' : NeighborhoodSystem α'} {V₁' : NeighborhoodSystem β'}

theorem Scott1980.Neighborhood.prodMap_comp {α'' β'' : Type*} {V₀'' : NeighborhoodSystem α''} {V₁'' : NeighborhoodSystem β''}
    (f' : ApproximableMap V₀' V₀'') (f : ApproximableMap V₀ V₀')
    (g' : ApproximableMap V₁' V₁'') (g : ApproximableMap V₁ V₁') :
    prodMap (f'.comp f) (g'.comp g) = (prodMap f' g').comp (prodMap f g) := by sorry
