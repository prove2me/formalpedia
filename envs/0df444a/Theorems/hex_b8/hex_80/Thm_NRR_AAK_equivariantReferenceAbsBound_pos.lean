-- Prove2me | Theorems.hex_b8.hex_80.Thm_NRR_AAK_equivariantReferenceAbsBound_pos
-- name    : NRR.AAK.equivariantReferenceAbsBound_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:32.578159+00:00
-- url     : https://prove2.me/theorems/b8803aa4-50c3-5aa6-80f8-4a64bc286ee1
-- title:
--   AAK: equivariant Reference Abs Bound pos
-- statement:
--   The AAK construction uses the equivariant Reference Abs Bound pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L111-L114
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L111-L114

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Definitions.hex_47.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantReferenceCoordinateMap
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

theorem NRR.AAK.equivariantReferenceAbsBound_pos (hp : Nat.Prime p) :
    0 < equivariantReferenceAbsBound hp := by sorry
