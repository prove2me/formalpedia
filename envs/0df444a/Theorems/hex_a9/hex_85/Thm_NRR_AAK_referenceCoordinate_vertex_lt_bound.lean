-- Prove2me | Theorems.hex_a9.hex_85.Thm_NRR_AAK_referenceCoordinate_vertex_lt_bound
-- name    : NRR.AAK.referenceCoordinate_vertex_lt_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:58.201348+00:00
-- url     : https://prove2.me/theorems/a985d7db-5f9e-5cb1-b6b4-9ac72b7882e2
-- title:
--   AAK: reference Coordinate vertex lt bound
-- statement:
--   The AAK construction uses the reference Coordinate vertex lt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L37-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L37-L54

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

theorem NRR.AAK.referenceCoordinate_vertex_lt_bound
    (hp : Nat.Prime p) (c : BarredPermutation p) (i : Fin p) :
    |(referenceCoordinateMap hp).vertexValue c i| < referenceCoordinateAbsBound hp := by sorry
