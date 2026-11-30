-- Prove2me | Theorems.hex_7d.hex_3f.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_succ
-- name    : Scott1980.Neighborhood.ApproximableMap.iterElem_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:18.332231+00:00
-- url     : https://prove2.me/theorems/7d3fd45d-8919-54bf-89fa-ff5097b1013d
-- title:
--   Approximable Map: iter Elem succ
-- statement:
--   `fⁿ⁺¹(⊥) = f(fⁿ(⊥))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L52-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise408.lean#L52-L56

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.iterElem_succ (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem (n + 1) = f.toElementMap (f.iterElem n) := by sorry
