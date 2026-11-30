-- Prove2me | Theorems.hex_a7.hex_f9.Thm_NRR_AAK_referenceCoordinateMap_deviation
-- name    : NRR.AAK.referenceCoordinateMap_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:00.529846+00:00
-- url     : https://prove2.me/theorems/a7f9f6d8-e4e0-582a-8fc3-2b65501601b6
-- title:
--   AAK: reference Coordinate Map deviation
-- statement:
--   The deviation of the coordinate reference map is exactly the S5 reference map.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L45-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L45-L56

import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_08.hex_19.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceCoordinateLift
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
open Geometry
open FoxNeuwirthOrderComplex
open FoxNeuwirthOrderComplex.AffinePrismObstruction
variable {p : Nat}

theorem NRR.AAK.referenceCoordinateMap_deviation
    (hp : Nat.Prime p) :
    (referenceCoordinateMap hp).deviation hp =
      ReferenceAffineOrbitCount.referenceMap hp := by sorry
