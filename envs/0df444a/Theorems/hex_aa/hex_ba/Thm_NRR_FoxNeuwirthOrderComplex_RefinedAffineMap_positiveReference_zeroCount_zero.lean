-- Prove2me | Theorems.hex_aa.hex_ba.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_positiveReference_zeroCount_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReference_zeroCount_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:21.900539+00:00
-- url     : https://prove2.me/theorems/aabac58f-4588-5000-a524-6289262b9f85
-- title:
--   Refined Affine Map: positive Reference zero Count zero
-- statement:
--   The positive level-zero refined count is the S5 reference orbit count.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L142-L169
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L142-L169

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReference_zeroCount_zero
    (hp : Nat.Prime p) :
    zeroCount hp 0
        (ofCoordinateAffineVertexMap (AAK.positiveEquivariantReferenceCoordinateMap hp)) =
      (PrimeOrbitCycle.orbitCycle hp).zeroCount
        (ReferenceAffineOrbitCount.referenceIndex hp) := by sorry
