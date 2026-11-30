-- Prove2me | Theorems.hex_d5.hex_1b.Thm_Scott1980_Neighborhood_trianglelefteq_prod_fst
-- name    : Scott1980.Neighborhood.trianglelefteq_prod_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:38.90813+00:00
-- url     : https://prove2.me/theorems/d51b3778-bf2d-59ee-a739-02db5dd100fc
-- title:
--   Neighborhood: trianglelefteq prod fst
-- statement:
--   **`A ⊴ prod A B`**, via `a ↦ ⟨a, ⊥⟩` / `proj₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L126-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L126-L128

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem Scott1980.Neighborhood.trianglelefteq_prod_fst : A ⊴ prod A B := by sorry
