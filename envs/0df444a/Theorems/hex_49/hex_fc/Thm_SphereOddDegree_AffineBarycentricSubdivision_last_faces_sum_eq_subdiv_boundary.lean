-- Prove2me | Theorems.hex_49.hex_fc.Thm_SphereOddDegree_AffineBarycentricSubdivision_last_faces_sum_eq_subdiv_boundary
-- name    : SphereOddDegree.AffineBarycentricSubdivision.last_faces_sum_eq_subdiv_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:39:29.703137+00:00
-- url     : https://prove2.me/theorems/49fcb370-7eef-4aa7-a476-87cd36a2d0be
-- title:
--   Affine Barycentric Subdivision: last faces sum eq subdiv boundary
-- statement:
--   The last-face sum equals `sd (∂ σ)` after reindexing by `lastFaceEquiv`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L313-L348
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricBoundaryCancellation.lean#L313-L348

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

theorem SphereOddDegree.AffineBarycentricSubdivision.last_faces_sum_eq_subdiv_boundary (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X (n + 1)) :
    (∑ π : Equiv.Perm (Fin (n + 2)),
        permSignCoeff R π •
          ((-1 : R) ^ (Fin.last (n + 1)).val •
            chainGenerator R X n
              (AlexanderWhitney.faceSimplex X n (Fin.last (n + 1))
                (barycentricSubdivSimplex X (n + 1) π σ))))
      = ∑ i : Fin (n + 2),
          (-1 : R) ^ i.val •
            barycentricSubdivisionGenerator R X n (AlexanderWhitney.faceSimplex X n i σ) := by sorry
