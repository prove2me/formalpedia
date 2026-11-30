-- Prove2me | Theorems.hex_ba.hex_1d.Thm_Scott1980_Neighborhood_Exercise619_GExpr_map_id
-- name    : Scott1980.Neighborhood.Exercise619.GExpr.map_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:09.884816+00:00
-- url     : https://prove2.me/theorems/ba1d5811-a676-555a-9c13-8d9adff7d135
-- title:
--   GExpr: map id
-- statement:
--   **Functor law 1 — `T(I_X) = I_{T(X)}`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L612-L628
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L612-L628

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_09.hex_96.Thm_Scott1980_Neighborhood_Exercise619_FExpr_map_id

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.GExpr.map_id : (T : GExpr) → (X : ScottSys) → T.map (idMap X.sys) = idMap (T.obj X).sys
  := by sorry
