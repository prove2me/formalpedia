-- Prove2me | Theorems.hex_97.hex_17.Thm_Scott1980_Neighborhood_NeighborhoodSystem_dagger_upSet_inter
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.dagger_upSet_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:24.50728+00:00
-- url     : https://prove2.me/theorems/9717bc04-4d30-509f-9933-3d16bb0439dd
-- title:
--   Neighborhood System: dagger up Set inter
-- statement:
--   **Definition 7.9 (remark 2).** "In that case `↓X ∩ ↓Y = ↓(X ∩ Y)`." When `{X, Y}` is
--   consistent (witness `Z ⊆ X ∩ Y`, `Z ∈ 𝒟`), the intersection `X ∩ Y` is again a neighbourhood,
--   so `↓X ∩ ↓Y = ↓(X ∩ Y)` is a neighbourhood of the prepared system `𝒟†`. (The unconditional set
--   identity `↓X ∩ ↓Y = ↓(X ∩ Y)` is Exercise 1.20's `upSet_inter`; the content here is membership
--   in `𝒟†`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L178-L181
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L178-L181

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.dagger_upSet_inter {X Y Z : Set α} (hX : V.mem X) (hY : V.mem Y) (hZ : V.mem Z)
    (hsub : Z ⊆ X ∩ Y) : V.dagger.mem (V.upSet X ∩ V.upSet Y) := by sorry
