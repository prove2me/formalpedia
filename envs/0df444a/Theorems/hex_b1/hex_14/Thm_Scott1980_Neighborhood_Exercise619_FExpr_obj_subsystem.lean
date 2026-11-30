-- Prove2me | Theorems.hex_b1.hex_14.Thm_Scott1980_Neighborhood_Exercise619_FExpr_obj_subsystem
-- name    : Scott1980.Neighborhood.Exercise619.FExpr.obj_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:54.231181+00:00
-- url     : https://prove2.me/theorems/b1149b13-159b-5372-8e95-5a092d511625
-- title:
--   FExpr: obj subsystem
-- statement:
--   **`λX. T(X)` is monotone on domains.** Whenever `X ◁ Y` we have `T(X) ◁ T(Y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L453-L458
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L453-L458

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.FExpr.obj_subsystem : (T : FExpr) → {X Y : ScottSys} → X.sys ◁ Y.sys →
    (T.obj X).sys ◁ (T.obj Y).sys
  := by sorry
