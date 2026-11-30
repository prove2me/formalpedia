-- Prove2me | Theorems.hex_7a.hex_4f.Thm_Scott1980_Neighborhood_toElementMap_leastMap_eq_sSup
-- name    : Scott1980.Neighborhood.toElementMap_leastMap_eq_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:40:17.52282+00:00
-- url     : https://prove2.me/theorems/7a4ffa4d-6651-56b9-b0ae-88f6003064b9
-- title:
--   Neighborhood: to Element Map least Map eq s Sup
-- statement:
--   **Exercise 3.28 (Scott 1981, PRG-19).** The least map's elementwise action is the least upper
--   bound of the active principal filters: `f₀(x) = ⊔ { ↑Yᵢ ∣ x ∈ [Xᵢ] }`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise328.lean#L104-L115
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise328.lean#L104-L115

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_24.hex_e0.Def_Scott1980_Neighborhood_Exercise328
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_leastMap_eq_sSup (L : List (Set α × Set β))
    (hL : ∀ p ∈ L, V₀.mem p.1 ∧ V₁.mem p.2)
    (hcons : ∀ {X}, V₀.mem X → V₁.mem (interYs V₁.master L X)) (x : V₀.Element) :
    (leastMap L hL hcons).toElementMap x
      = V₁.sSup (leastMapVals L hL x) (leastMapVals_bounded hL hcons x) := by sorry
