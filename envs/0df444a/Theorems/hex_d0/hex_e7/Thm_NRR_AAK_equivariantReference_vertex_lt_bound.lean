-- Prove2me | Theorems.hex_d0.hex_e7.Thm_NRR_AAK_equivariantReference_vertex_lt_bound
-- name    : NRR.AAK.equivariantReference_vertex_lt_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:10.871163+00:00
-- url     : https://prove2.me/theorems/d0e7be15-8082-5ffb-a130-6775914c5131
-- title:
--   AAK: equivariant Reference vertex lt bound
-- statement:
--   The AAK construction uses the equivariant Reference vertex lt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L116-L139
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L116-L139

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

theorem NRR.AAK.equivariantReference_vertex_lt_bound
    (hp : Nat.Prime p) (c : BarredPermutation p) (i : Fin p) :
    |(equivariantReferenceCoordinateMap hp).vertexValue c i| <
      equivariantReferenceAbsBound hp := by sorry
