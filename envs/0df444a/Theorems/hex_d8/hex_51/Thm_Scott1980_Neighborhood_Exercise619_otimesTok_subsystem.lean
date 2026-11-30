-- Prove2me | Theorems.hex_d8.hex_51.Thm_Scott1980_Neighborhood_Exercise619_otimesTok_subsystem
-- name    : Scott1980.Neighborhood.Exercise619.otimesTok_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:15.94528+00:00
-- url     : https://prove2.me/theorems/d8517abc-07d6-541b-98be-1c4ec2cfcd38
-- title:
--   Exercise619: otimes Tok subsystem
-- statement:
--   The smash product carries the subsystem relation componentwise.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L246-L269
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L246-L269

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.otimesTok_subsystem (h0 : A₀.sys ◁ B₀.sys) (h1 : A₁.sys ◁ B₁.sys) :
    (A₀.otimes A₁).sys ◁ (B₀.otimes B₁).sys := by sorry
