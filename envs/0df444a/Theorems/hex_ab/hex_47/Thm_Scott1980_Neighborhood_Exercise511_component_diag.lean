-- Prove2me | Theorems.hex_ab.hex_47.Thm_Scott1980_Neighborhood_Exercise511_component_diag
-- name    : Scott1980.Neighborhood.Exercise511.component_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:01:59.425215+00:00
-- url     : https://prove2.me/theorems/ab47de5b-755d-5c43-8566-94fa11835982
-- title:
--   Exercise511: component diag
-- statement:
--   **Exercise 5.11 (Scott 1981, PRG-19).** Scott's emphasised property: *all* components of
--   `diag(x)` equal `x`, i.e. `diag(x) = ⟨x⟩ₙ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L134-L143
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L134-L143

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.component_diag (x : V.Element) (n : ℕ) :
    component ((diag V).toElementMap x) n = x := by sorry
