-- Prove2me | Theorems.hex_6e.hex_6b.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivSimplex_def
-- name    : SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivSimplex_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:59:24.435184+00:00
-- url     : https://prove2.me/theorems/6e6b1957-a227-5e40-8ef4-cee288c6f9e9
-- title:
--   Affine Barycentric Subdivision: barycentric Subdiv Simplex def
-- statement:
--   The identity permutation summand is the singular simplex obtained by
--   precomposition with the identity-order affine subdivision simplex. This is not
--   simplified to `σ`; the identity-order affine summand is only one subsimplex of
--   barycentric subdivision, not the identity map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L100-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean#L100-L104

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivSimplex_def (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    barycentricSubdivSimplex X n π σ =
      continuousMapAsSingularSimplex X n
        ((singularSimplexAsContinuousMap X n σ).comp (affineSubdivContinuousMap n π)) := by sorry
