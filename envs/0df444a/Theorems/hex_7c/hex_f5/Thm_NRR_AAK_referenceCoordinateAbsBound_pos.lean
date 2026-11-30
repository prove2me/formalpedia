-- Prove2me | Theorems.hex_7c.hex_f5.Thm_NRR_AAK_referenceCoordinateAbsBound_pos
-- name    : NRR.AAK.referenceCoordinateAbsBound_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:21.351944+00:00
-- url     : https://prove2.me/theorems/7cf5e1cc-bba9-5a95-90ca-b7166d6a18c5
-- title:
--   AAK: reference Coordinate Abs Bound pos
-- statement:
--   The AAK construction uses the reference Coordinate Abs Bound pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L32-L35
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L32-L35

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

theorem NRR.AAK.referenceCoordinateAbsBound_pos (hp : Nat.Prime p) :
    0 < referenceCoordinateAbsBound hp := by sorry
