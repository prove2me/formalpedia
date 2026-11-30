-- Prove2me | Theorems.hex_6a.hex_43.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_succ
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:35.180076+00:00
-- url     : https://prove2.me/theorems/6a431391-97cd-5396-85fd-548ec878a3dd
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Homotopy Linear Map succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the barycentric Subdivision Iter Homotopy Linear Map succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L76-L81
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L76-L81

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_succ
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X n) :
    barycentricSubdivisionIterHomotopyLinearMap R X (N+1) n c
      = barycentricSubdivisionIterHomotopyLinearMap R X N n c
        + barycentricSubdivisionIterLinearMap R X N (n+1)
            ((barycentricSubdivisionHomotopyLinearMap R X n).hom c) := by sorry
