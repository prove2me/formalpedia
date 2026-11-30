-- Prove2me | Theorems.hex_9b.hex_5c.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterLinearMap_commutes_boundary
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_commutes_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:17.990324+00:00
-- url     : https://prove2.me/theorems/9b5cc6b4-1c98-5f6c-be46-335eb6ff1bc0
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter Linear Map commutes boundary
-- statement:
--   **`sd^N` commutes with the boundary** (degree-wise, pointwise form). This is
--   the chain-map condition of `barycentricSubdivisionIterChainMap`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L50-L58
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L50-L58

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterLinearMap_commutes_boundary
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) (c : singularChainGroup R X (n+1)) :
    (singularBoundary R X n).hom (barycentricSubdivisionIterLinearMap R X N (n+1) c)
      = barycentricSubdivisionIterLinearMap R X N n ((singularBoundary R X n).hom c) := by sorry
