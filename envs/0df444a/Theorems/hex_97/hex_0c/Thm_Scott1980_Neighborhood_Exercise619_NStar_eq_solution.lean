-- Prove2me | Theorems.hex_97.hex_0c.Thm_Scott1980_Neighborhood_Exercise619_NStar_eq_solution
-- name    : Scott1980.Neighborhood.Exercise619.NStar_eq_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:21.724007+00:00
-- url     : https://prove2.me/theorems/970cfd14-b36e-5a9c-be6e-20e55d765469
-- title:
--   Exercise619: NStar eq solution
-- statement:
--   **`N* ≅ N ⊕ (N ⊗ N*)` has a solution** for any rooted datum domain `N` (the strict streams over
--   `N`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L129-L132
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L129-L132

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.NStar_eq_solution (N : ScottSys) (hN : ([] : Str) ∈ N.sys.master) :
    ∃ (Γ : Set Str) (h : Γ.Nonempty),
      (singletonSys Γ h).sys ◁ ((NStarExpr N).obj (singletonSys Γ h)).sys := by sorry
