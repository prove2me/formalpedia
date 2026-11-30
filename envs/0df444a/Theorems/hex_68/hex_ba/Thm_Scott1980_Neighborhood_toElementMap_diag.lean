-- Prove2me | Theorems.hex_68.hex_ba.Thm_Scott1980_Neighborhood_toElementMap_diag
-- name    : Scott1980.Neighborhood.toElementMap_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:54:21.922693+00:00
-- url     : https://prove2.me/theorems/68bab1f3-44c7-51ce-936c-3124f30f5f60
-- title:
--   Neighborhood: to Element Map diag
-- statement:
--   **Exercise 3.14 (Scott 1981, PRG-19).** `diag(x) = ⟨x, x⟩` for every `x ∈ |𝒟|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L49-L51
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise314.lean#L49-L51

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7b.hex_f9.Def_Scott1980_Neighborhood_Exercise314
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.toElementMap_diag (x : V.Element) :
    (diag V).toElementMap x = pair x x := by sorry
