-- Prove2me | Theorems.hex_99.hex_75.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_positiveReferenceApproximation_zeroCount
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReferenceApproximation_zeroCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:24:21.90842+00:00
-- url     : https://prove2.me/theorems/997598a1-9d57-5df0-893d-c2c7977ad83c
-- title:
--   Refined Affine Map: positive Reference Approximation zero Count
-- statement:
--   The Refined Affine Map construction uses the positive Reference Approximation zero Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L260-L265
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedReferenceApproximation.lean#L260-L265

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.positiveReferenceApproximation_zeroCount
    (hp : Nat.Prime p) :
    (positiveReferenceApproximation hp).zeroCount =
      (PrimeOrbitCycle.orbitCycle hp).zeroCount
        (ReferenceAffineOrbitCount.referenceIndex hp) := by sorry
