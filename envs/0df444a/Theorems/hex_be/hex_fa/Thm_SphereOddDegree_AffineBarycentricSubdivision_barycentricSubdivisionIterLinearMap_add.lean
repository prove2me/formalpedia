-- Prove2me | Theorems.hex_be.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_add
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:56.105414+00:00
-- url     : https://prove2.me/theorems/befa78a1-61df-513e-ad62-8304e685bad1
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Linear Map add
-- statement:
--   `sd^(a+b) = sd^a ∘ sd^b` degree-wise.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L62-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L62-L72

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_add (R : Type) [CommRing R] (a b n : ℕ)
    (c : singularChainGroup R X n) :
    barycentricSubdivisionIterLinearMap R X (a + b) n c
      = barycentricSubdivisionIterLinearMap R X a n
          (barycentricSubdivisionIterLinearMap R X b n c) := by sorry
