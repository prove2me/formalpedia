-- Prove2me | Theorems.hex_58.hex_cf.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_negativeReference_zeroCount_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReference_zeroCount_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:53.016337+00:00
-- url     : https://prove2.me/theorems/58cfd618-3154-50f4-86f4-c1fb8e6d3860
-- title:
--   Refined Affine Map: negative Reference zero Count zero
-- statement:
--   The negative level-zero refined count is zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L195-L204
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L195-L204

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReference_zeroCount_zero
    (hp : Nat.Prime p) :
    zeroCount hp 0
        (ofCoordinateAffineVertexMap (AAK.negativeEquivariantReferenceCoordinateMap hp)) = 0 := by sorry
