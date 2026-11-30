-- Prove2me | Theorems.hex_bf.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIter_induces_identity_on_homology
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_induces_identity_on_homology
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:03.841136+00:00
-- url     : https://prove2.me/theorems/bf96a8ea-a7c6-4b98-9c13-9a653f542066
-- title:
--   Affine Barycentric Subdivision: barycentric Subdivision Iter induces identity on homology
-- statement:
--   **`sd^N` induces the identity on homology.**
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L136-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean#L136-L141

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIter_induces_identity_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    HomologicalComplex.homologyMap (barycentricSubdivisionIterChainMap R X N) n
      = 𝟙 ((singularChainComplex R X).homology n) := by sorry
