-- Prove2me | Theorems.hex_90.hex_a6.Thm_Scott1980_Neighborhood_funIter_isomorphic
-- name    : Scott1980.Neighborhood.funIter_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:31:08.725017+00:00
-- url     : https://prove2.me/theorems/90a6e124-be61-5406-985c-b97363b54e39
-- title:
--   Neighborhood: fun Iter isomorphic
-- statement:
--   **Exercise 3.24(ii).** `(𝒟₀ → 𝒟₁^∞) ≅ (𝒟₀ → 𝒟₁)^∞`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Iter.lean#L151-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise324Iter.lean#L151-L152

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6b.hex_1e.Def_Scott1980_Neighborhood_Exercise324Iter
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.funIter_isomorphic : funSpace V₀ (iterSys V₁) ≅ᴰ iterSys (funSpace V₀ V₁) := by sorry
