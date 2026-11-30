-- Prove2me | Theorems.hex_b0.hex_c8.Thm_Scott1980_Neighborhood_ApproximableMap_comp_self_iterElem
-- name    : Scott1980.Neighborhood.ApproximableMap.comp_self_iterElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:04:27.412657+00:00
-- url     : https://prove2.me/theorems/b0c8b61c-ec9b-5ff0-9cd9-142b3aa19aa4
-- title:
--   Approximable Map: comp self iter Elem
-- statement:
--   `(f²)ⁿ(⊥) = f^{2n}(⊥)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L152-L158
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L152-L158

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.comp_self_iterElem (f : ApproximableMap V V) (n : ℕ) :
    (f.comp f).iterElem n = f.iterElem (2 * n) := by sorry
