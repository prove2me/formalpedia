-- Prove2me | Theorems.hex_ca.hex_f9.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_eq_iterate
-- name    : Scott1980.Neighborhood.ApproximableMap.iterElem_eq_iterate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:41:29.176609+00:00
-- url     : https://prove2.me/theorems/caf98e62-14bc-514b-bc29-506a0eba812e
-- title:
--   Approximable Map: iter Elem eq iterate
-- statement:
--   `fⁿ(⊥)` agrees with the iterated elementwise function `(f(·))^[n] ⊥` — Scott's `fⁿ(⊥)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L195-L206
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L195-L206

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.iterElem_eq_iterate (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem n = (f.toElementMap)^[n] V.bot := by sorry
