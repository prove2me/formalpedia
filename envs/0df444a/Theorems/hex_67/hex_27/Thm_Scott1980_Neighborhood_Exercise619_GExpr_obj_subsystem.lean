-- Prove2me | Theorems.hex_67.hex_27.Thm_Scott1980_Neighborhood_Exercise619_GExpr_obj_subsystem
-- name    : Scott1980.Neighborhood.Exercise619.GExpr.obj_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:09.719712+00:00
-- url     : https://prove2.me/theorems/672798d2-ad97-55f4-920f-9c4e393487dc
-- title:
--   GExpr: obj subsystem
-- statement:
--   **`λX. T(X)` is monotone on domains.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L669-L676
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L669-L676

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_b1.hex_14.Thm_Scott1980_Neighborhood_Exercise619_FExpr_obj_subsystem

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

theorem Scott1980.Neighborhood.Exercise619.GExpr.obj_subsystem : (T : GExpr) → {X Y : ScottSys} → X.sys ◁ Y.sys →
    (T.obj X).sys ◁ (T.obj Y).sys
  := by sorry
