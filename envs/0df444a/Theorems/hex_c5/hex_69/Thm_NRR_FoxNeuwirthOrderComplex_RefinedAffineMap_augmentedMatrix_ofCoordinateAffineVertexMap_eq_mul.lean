-- Prove2me | Theorems.hex_c5.hex_69.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_augmentedMatrix_ofCoordinateAffineVertexMap_eq_mul
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.augmentedMatrix_ofCoordinateAffineVertexMap_eq_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:36.515868+00:00
-- url     : https://prove2.me/theorems/c569e850-93e6-57cd-9a7d-dc9f61a9b7c7
-- title:
--   Refined Affine Map: augmented Matrix of Coordinate Affine Vertex Map eq mul
-- statement:
--   Sampling an original affine map on a refined simplex multiplies the original augmented matrix
--   by the subdivision vertex matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L53-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L53-L109

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.augmentedMatrix_ofCoordinateAffineVertexMap_eq_mul
    (hp : Nat.Prime p) (N : Nat)
    (F : CoordinateAffineVertexMap p) (q : TopCell hp N) :
    augmentedMatrix hp N (ofCoordinateAffineVertexMap F) q =
      originalAugmentedMatrix hp F (ReferenceAffineOrbitCount.topRepr hp q.1) *
        AffineSubdivisionDeterminant.iterVertexMatrix (p - 1) N
          (fun k => Simplex.refinementIndexPerm (q.2 k)) := by sorry
