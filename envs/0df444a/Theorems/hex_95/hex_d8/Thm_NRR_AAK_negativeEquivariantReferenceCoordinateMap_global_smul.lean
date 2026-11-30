-- Prove2me | Theorems.hex_95.hex_d8.Thm_NRR_AAK_negativeEquivariantReferenceCoordinateMap_global_smul
-- name    : NRR.AAK.negativeEquivariantReferenceCoordinateMap_global_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:05:10.875353+00:00
-- url     : https://prove2.me/theorems/95d89c72-c232-5061-a9d3-f7f249b1ec2e
-- title:
--   AAK: negative Equivariant Reference Coordinate Map global smul
-- statement:
--   The AAK construction uses the negative Equivariant Reference Coordinate Map global smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L221-L248
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L221-L248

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

theorem NRR.AAK.negativeEquivariantReferenceCoordinateMap_global_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (x : Realization p) :
    (negativeEquivariantReferenceCoordinateMap hp).globalValue (g • x) =
      g • (negativeEquivariantReferenceCoordinateMap hp).globalValue x := by sorry
