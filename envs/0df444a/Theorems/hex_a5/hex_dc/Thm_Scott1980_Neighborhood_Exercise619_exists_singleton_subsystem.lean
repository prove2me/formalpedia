-- Prove2me | Theorems.hex_a5.hex_dc.Thm_Scott1980_Neighborhood_Exercise619_exists_singleton_subsystem
-- name    : Scott1980.Neighborhood.Exercise619.exists_singleton_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:46.206109+00:00
-- url     : https://prove2.me/theorems/a5dc2d7b-74c5-5829-b782-9b66ea90eb9e
-- title:
--   Exercise619: exists singleton subsystem
-- statement:
--   **The conclusion of Exercise 6.20 (object level): `{Γ} ◁ T({Γ})`, so Theorem 6.14 applies.**
--   From the fixed point `Γ = tok(T({Γ}))`, the one-neighbourhood system `{Γ}` is a subsystem of
--   `T({Γ})`: they share the master `Γ`, and `Γ` is a (the master) neighbourhood of `T({Γ})`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L748-L767
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619PartB.lean#L748-L767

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

theorem Scott1980.Neighborhood.Exercise619.exists_singleton_subsystem (T : FExpr) (hT : T.RootedConst) :
    ∃ (Γ : Set Str) (h : Γ.Nonempty),
      (singletonSys Γ h).sys ◁ (T.obj (singletonSys Γ h)).sys := by sorry
