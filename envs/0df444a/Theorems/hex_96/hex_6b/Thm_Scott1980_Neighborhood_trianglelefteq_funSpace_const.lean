-- Prove2me | Theorems.hex_96.hex_6b.Thm_Scott1980_Neighborhood_trianglelefteq_funSpace_const
-- name    : Scott1980.Neighborhood.trianglelefteq_funSpace_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:32:09.782555+00:00
-- url     : https://prove2.me/theorems/966bef1c-7ff2-550c-9119-1bc12794eb33
-- title:
--   Neighborhood: trianglelefteq fun Space const
-- statement:
--   **`B ⊴ funSpace A B`**, via `b ↦ (λ_. b)` / evaluation at `⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L188-L190
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L188-L190

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.trianglelefteq_funSpace_const : B ⊴ funSpace A B := by sorry
