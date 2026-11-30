-- Prove2me | Theorems.hex_55.hex_b6.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_determinant_ofCoordinateAffineVertexMap
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.determinant_ofCoordinateAffineVertexMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:52.96103+00:00
-- url     : https://prove2.me/theorems/55b64bce-377f-4b78-acdf-f8673f8ea311
-- title:
--   Refined Affine Map: determinant of Coordinate Affine Vertex Map
-- statement:
--   Determinant factorization for an original affine map on a refined simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L112-L121
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceSubdivisionRegular.lean#L112-L121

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.determinant_ofCoordinateAffineVertexMap
    (hp : Nat.Prime p) (N : Nat)
    (F : CoordinateAffineVertexMap p) (q : TopCell hp N) :
    determinant hp N (ofCoordinateAffineVertexMap F) q =
      (F.deviation hp).determinant (ReferenceAffineOrbitCount.topRepr hp q.1) *
        Matrix.det (AffineSubdivisionDeterminant.iterVertexMatrix (p - 1) N
          (fun k => Simplex.refinementIndexPerm (q.2 k))) := by sorry
