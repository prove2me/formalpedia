-- Prove2me | Theorems.hex_4f.hex_56.Thm_Scott1980_Neighborhood_trianglelefteq_prod_snd
-- name    : Scott1980.Neighborhood.trianglelefteq_prod_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:07:59.00019+00:00
-- url     : https://prove2.me/theorems/4f564b54-d1ae-51a7-9bf3-ae55b690d6ad
-- title:
--   Neighborhood: trianglelefteq prod snd
-- statement:
--   **`B ⊴ prod A B`**, via `b ↦ ⟨⊥, b⟩` / `proj₁`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L131-L133
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L131-L133

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.trianglelefteq_prod_snd : B ⊴ prod A B := by sorry
