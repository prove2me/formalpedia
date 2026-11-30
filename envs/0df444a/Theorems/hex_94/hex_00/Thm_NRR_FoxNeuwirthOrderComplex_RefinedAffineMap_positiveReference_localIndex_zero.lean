-- Prove2me | Theorems.hex_94.hex_00.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_positiveReference_localIndex_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReference_localIndex_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:29.680488+00:00
-- url     : https://prove2.me/theorems/9400f0fa-9746-57b8-bab3-2bd015c5c677
-- title:
--   Refined Affine Map: positive Reference local Index zero
-- statement:
--   Positive-reference local indices at level zero are exactly the S5 reference indices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L83-L139
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L83-L139

import Definitions.hex_fd.hex_8f.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionZeroFreeApproximation
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
import Definitions.hex_11.hex_0a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedReferenceApproximation
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReference_localIndex_zero
    (hp : Nat.Prime p) (q : TopCell hp 0) :
    localIndex hp 0
        (ofCoordinateAffineVertexMap (AAK.positiveEquivariantReferenceCoordinateMap hp)) q =
      ReferenceAffineOrbitCount.referenceIndex hp q.1 := by sorry
