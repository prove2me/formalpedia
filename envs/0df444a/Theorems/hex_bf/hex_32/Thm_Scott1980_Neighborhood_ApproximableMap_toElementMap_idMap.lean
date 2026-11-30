-- Prove2me | Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
-- name    : Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:46.429157+00:00
-- url     : https://prove2.me/theorems/bf32a773-52b9-53a8-895f-30a15e3307f3
-- title:
--   Approximable Map: to Element Map id Map
-- statement:
--   **Proposition 2.6(i) (Scott 1981, PRG-19).** The identity mapping acts as the identity on
--   elements: `I_D(x) = x`. (`→`: `X ∈ x`, `X ⊆ Y ∈ 𝒟` gives `Y ∈ x` by `up_mem`; `←`: take `X = Y`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L263-L270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L263-L270

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap (x : V₀.Element) : (idMap V₀).toElementMap x = x := by sorry
