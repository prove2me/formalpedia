-- Prove2me | Theorems.hex_9e.hex_3e.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_negativeReferenceApproximation_zeroCount
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReferenceApproximation_zeroCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:21.935374+00:00
-- url     : https://prove2.me/theorems/9e3e6394-3ac5-5735-8738-8d0c1dce414d
-- title:
--   Refined Affine Map: negative Reference Approximation zero Count
-- statement:
--   The Refined Affine Map construction uses the negative Reference Approximation zero Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L267-L270
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L267-L270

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.negativeReferenceApproximation_zeroCount
    (hp : Nat.Prime p) :
    (negativeReferenceApproximation hp).zeroCount = 0 := by sorry
