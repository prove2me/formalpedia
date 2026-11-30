-- Prove2me | Theorems.hex_6a.hex_60.Thm_Scott1980_Neighborhood_Exercise619_algHom_fix
-- name    : Scott1980.Neighborhood.Exercise619.algHom_fix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:41.77698+00:00
-- url     : https://prove2.me/theorems/6a608ab6-6f6c-5bd2-a86a-9ede29a47cf3
-- title:
--   Exercise619: alg Hom fix
-- statement:
--   **Every homomorphism `g : Exp → D` is a fixed point** of the operator `λh. k ∘ T(h) ∘ j`. This is
--   the homomorphism square `g ∘ i = k ∘ T(g)` (`g.comm`) rearranged by `i ∘ j = I`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L488-L498
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L488-L498

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {N : ScottSys} (hN : ([] : Str) ∈ N.sys.master) (B : TAlgebra (TexpF N))

theorem Scott1980.Neighborhood.Exercise619.algHom_fix (g : AlgHom (ExpAlg N hN) B) :
    g.hom.1 = (algStr B).comp (((Texp N).map g.hom.1).comp (expInv N hN)) := by sorry
