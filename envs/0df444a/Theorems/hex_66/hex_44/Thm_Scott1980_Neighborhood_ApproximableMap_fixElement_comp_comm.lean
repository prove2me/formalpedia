-- Prove2me | Theorems.hex_66.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_comp_comm
-- name    : Scott1980.Neighborhood.ApproximableMap.fixElement_comp_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:29:42.153368+00:00
-- url     : https://prove2.me/theorems/6644dffa-a488-5584-a516-ec65587e2f73
-- title:
--   Approximable Map: fix Element comp comm
-- statement:
--   **Exercise 4.20 (Scott 1981, PRG-19).** `fix(f ∘ g) = f(fix(g ∘ f))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise420.lean#L49-L65
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise420.lean#L49-L65

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_a5.hex_ee.Def_Scott1980_Neighborhood_Exercise420
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixElement_comp_comm (f g : ApproximableMap V V) :
    (f.comp g).fixElement = f.toElementMap (g.comp f).fixElement := by sorry
