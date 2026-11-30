-- Prove2me | Theorems.hex_6d.hex_b7.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionLinearMap_commutes_boundary
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_commutes_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:32:16.266603+00:00
-- url     : https://prove2.me/theorems/6db75e10-005a-59cc-8d73-3b3f18220d5d
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Linear Map commutes boundary
-- statement:
--   **Chain-level boundary commutation.** Degree-wise barycentric subdivision is
--   a chain map for the singular boundary:
--   ```text
--   sd ≫ ∂ = ∂ ≫ sd.
--   ```
--   This lifts the generator-level cancellation to all chains by coproduct
--   extensionality.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryChainMap.lean#L61-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryChainMap.lean#L61-L85

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Mathlib
import Definitions.hex_42.hex_ae.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryChainMap
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionLinearMap_commutes_boundary
    (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    barycentricSubdivisionLinearMap R X (n + 1) ≫ singularBoundary R X n
      = singularBoundary R X n ≫ barycentricSubdivisionLinearMap R X n := by sorry
