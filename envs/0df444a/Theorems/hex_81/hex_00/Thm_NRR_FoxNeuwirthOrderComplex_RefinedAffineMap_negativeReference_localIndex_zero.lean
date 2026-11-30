-- Prove2me | Theorems.hex_81.hex_00.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_negativeReference_localIndex_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReference_localIndex_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:56.164471+00:00
-- url     : https://prove2.me/theorems/8100443d-1101-52ce-bcd2-5d22f5be3d4d
-- title:
--   Refined Affine Map: negative Reference local Index zero
-- statement:
--   The negative shifted reference has no positive local intersection on any level-zero top
--   simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L173-L192
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L173-L192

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReference_localIndex_zero
    (hp : Nat.Prime p) (q : TopCell hp 0) :
    localIndex hp 0
        (ofCoordinateAffineVertexMap (AAK.negativeEquivariantReferenceCoordinateMap hp)) q = 0 := by sorry
