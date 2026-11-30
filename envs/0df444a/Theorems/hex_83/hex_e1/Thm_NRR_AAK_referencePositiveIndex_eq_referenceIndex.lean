-- Prove2me | Theorems.hex_83.hex_e1.Thm_NRR_AAK_referencePositiveIndex_eq_referenceIndex
-- name    : NRR.AAK.referencePositiveIndex_eq_referenceIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:09.457174+00:00
-- url     : https://prove2.me/theorems/83e1dbbe-cea1-50fe-aa22-e682c58a3986
-- title:
--   AAK: reference Positive Index eq reference Index
-- statement:
--   The positive-index cochain of the coordinate lift is the S5 reference-index cochain.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L97-L114
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ReferenceCoordinateLift.lean#L97-L114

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

theorem NRR.AAK.referencePositiveIndex_eq_referenceIndex
    (hp : Nat.Prime p) :
    AffinePrismObstruction.positiveIndex hp (referenceCoordinateMap hp) =
      ReferenceAffineOrbitCount.referenceIndex hp := by sorry
