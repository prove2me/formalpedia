-- Prove2me | Theorems.hex_be.hex_83.Thm_Scott1980_Neighborhood_Exercise619_NStar_over_N_exists
-- name    : Scott1980.Neighborhood.Exercise619.NStar_over_N_exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:32.940131+00:00
-- url     : https://prove2.me/theorems/be83c3fe-5745-5ca6-a433-090596d581bd
-- title:
--   Exercise619: NStar over N exists
-- statement:
--   **Chaining the equations.** The solution `N` to the first equation is itself a rooted domain
--   (`Λ ∈ tok(N)`, since its token set is the fixed point `Γ₁ ∋ Λ`), so it is a legitimate datum domain
--   for the third: `N*` exists *over the very `N` produced by* `N ≅ {{0},{0,Λ}} ⊕ N`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L137-L142
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L137-L142

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.NStar_over_N_exists :
    ∃ N : ScottSys, ([] : Str) ∈ N.sys.master ∧
      ∃ (Γ : Set Str) (h : Γ.Nonempty),
        (singletonSys Γ h).sys ◁ ((NStarExpr N).obj (singletonSys Γ h)).sys := by sorry
