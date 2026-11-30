-- Prove2me | Theorems.hex_97.hex_c7.Thm_NRR_AAK_positiveReferenceIndex_eq_referenceIndex
-- name    : NRR.AAK.positiveReferenceIndex_eq_referenceIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:10.714819+00:00
-- url     : https://prove2.me/theorems/97c78db6-7a4f-5012-9bbd-d66b1783231b
-- title:
--   AAK: positive Reference Index eq reference Index
-- statement:
--   Positive local indices of the shifted reference map equal the S5 reference indices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L109-L118
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L109-L118

import Definitions.hex_08.hex_19.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceCoordinateLift
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.AAK
open scoped BigOperators
open FoxNeuwirthOrderComplex
variable {p : Nat}

theorem NRR.AAK.positiveReferenceIndex_eq_referenceIndex
    (hp : Nat.Prime p) :
    AffinePrismObstruction.positiveIndex hp (positiveReferenceCoordinateMap hp) =
      ReferenceAffineOrbitCount.referenceIndex hp := by sorry
