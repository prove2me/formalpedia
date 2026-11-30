-- Prove2me | Theorems.hex_9d.hex_ca.Thm_NRR_AAK_positiveEquivariantReferenceCoordinateMap_global_smul
-- name    : NRR.AAK.positiveEquivariantReferenceCoordinateMap_global_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:50.765571+00:00
-- url     : https://prove2.me/theorems/9dca1519-56e1-56c6-818c-fdf39abe140a
-- title:
--   AAK: positive Equivariant Reference Coordinate Map global smul
-- statement:
--   The AAK construction uses the positive Equivariant Reference Coordinate Map global smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L192-L219
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L192-L219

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

theorem NRR.AAK.positiveEquivariantReferenceCoordinateMap_global_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) (x : Realization p) :
    (positiveEquivariantReferenceCoordinateMap hp).globalValue (g • x) =
      g • (positiveEquivariantReferenceCoordinateMap hp).globalValue x := by sorry
