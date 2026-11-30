-- Prove2me | Theorems.hex_81.hex_a8.Thm_NRR_AAK_negativeReferenceCoordinateMap_deviation
-- name    : NRR.AAK.negativeReferenceCoordinateMap_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:46.13938+00:00
-- url     : https://prove2.me/theorems/81a8b96a-72da-5426-988a-7a59c00ba5c6
-- title:
--   AAK: negative Reference Coordinate Map deviation
-- statement:
--   Subtracting a common offset leaves the deviation map unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L60-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L60-L68

import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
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
open FoxNeuwirthOrderComplex
variable {p : Nat}

theorem NRR.AAK.negativeReferenceCoordinateMap_deviation
    (hp : Nat.Prime p) :
    (negativeReferenceCoordinateMap hp).deviation hp =
      ReferenceAffineOrbitCount.referenceMap hp := by sorry
