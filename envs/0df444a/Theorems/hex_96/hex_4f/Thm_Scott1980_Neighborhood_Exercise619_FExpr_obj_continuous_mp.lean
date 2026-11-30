-- Prove2me | Theorems.hex_96.hex_4f.Thm_Scott1980_Neighborhood_Exercise619_FExpr_obj_continuous_mp
-- name    : Scott1980.Neighborhood.Exercise619.FExpr.obj_continuous_mp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:07.850127+00:00
-- url     : https://prove2.me/theorems/964fc90f-8c3d-54fa-b251-ecbcee905832
-- title:
--   FExpr: obj continuous mp
-- statement:
--   Forward direction of continuity on domains: a neighbourhood of `T(U)` is a neighbourhood of some
--   `T(D)` with `D ∈ ℱ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L470-L490
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L470-L490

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

theorem Scott1980.Neighborhood.Exercise619.FExpr.obj_continuous_mp : (T : FExpr) → {ℱ : Set ScottSys} → {U : ScottSys} →
    DirectedOn (fun a b => a.sys ◁ b.sys) ℱ → ℱ.Nonempty →
    (∀ D ∈ ℱ, D.sys ◁ U.sys) → (∀ X, U.sys.mem X ↔ ∃ D ∈ ℱ, D.sys.mem X) →
    {W : Set Str} → (T.obj U).sys.mem W → ∃ D ∈ ℱ, (T.obj D).sys.mem W
  := by sorry
