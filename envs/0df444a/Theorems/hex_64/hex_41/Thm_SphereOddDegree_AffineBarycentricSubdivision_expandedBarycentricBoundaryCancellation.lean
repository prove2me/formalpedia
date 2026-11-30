-- Prove2me | Theorems.hex_64.hex_41.Thm_SphereOddDegree_AffineBarycentricSubdivision_expandedBarycentricBoundaryCancellation
-- name    : SphereOddDegree.AffineBarycentricSubdivision.expandedBarycentricBoundaryCancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:14.189534+00:00
-- url     : https://prove2.me/theorems/6441a130-1e5a-4a15-80ee-d0af7ae9440e
-- title:
--   Affine Barycentric Subdivision: expanded Barycentric Boundary Cancellation
-- statement:
--   **Expanded barycentric boundary cancellation on a generator.**
--   The singular boundary of the barycentric subdivision of a generator equals the
--   barycentric subdivision of its boundary:
--   ```text
--   ∂ (sd σ) = sd (∂ σ).
--   ```
--   This is proved over the actual expanded sums, splitting the boundary of the
--   subdivision into internal faces (which cancel) and last faces (which reindex to
--   `sd (∂ σ)`).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L361-L408
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L361-L408

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
import Definitions.hex_ac.hex_88.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineLastFaceIdentity
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Mathlib
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.expandedBarycentricBoundaryCancellation (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (singularBoundary R X n).hom (barycentricSubdivisionGenerator R X (n + 1) σ)
      = (barycentricSubdivisionLinearMap R X n).hom
          ((singularBoundary R X n).hom (chainGenerator R X (n + 1) σ)) := by sorry
