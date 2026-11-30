-- Prove2me | Theorems.hex_88.hex_21.Thm_NRR_AAK_positiveReferenceCoordinateMap_deviation
-- name    : NRR.AAK.positiveReferenceCoordinateMap_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:39.467276+00:00
-- url     : https://prove2.me/theorems/882107a6-7873-547b-9a87-e44a67c598e8
-- title:
--   AAK: positive Reference Coordinate Map deviation
-- statement:
--   Adding a common offset leaves the deviation map unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L98-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L98-L106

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

theorem NRR.AAK.positiveReferenceCoordinateMap_deviation
    (hp : Nat.Prime p) :
    (positiveReferenceCoordinateMap hp).deviation hp =
      ReferenceAffineOrbitCount.referenceMap hp := by sorry
