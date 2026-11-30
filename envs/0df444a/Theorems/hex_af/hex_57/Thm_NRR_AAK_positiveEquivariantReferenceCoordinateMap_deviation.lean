-- Prove2me | Theorems.hex_af.hex_57.Thm_NRR_AAK_positiveEquivariantReferenceCoordinateMap_deviation
-- name    : NRR.AAK.positiveEquivariantReferenceCoordinateMap_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:04:38.870163+00:00
-- url     : https://prove2.me/theorems/af57dad2-d889-5b14-8a76-ca86d2861893
-- title:
--   AAK: positive Equivariant Reference Coordinate Map deviation
-- statement:
--   The AAK construction uses the positive Equivariant Reference Coordinate Map deviation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L170-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L170-L179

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

theorem NRR.AAK.positiveEquivariantReferenceCoordinateMap_deviation
    (hp : Nat.Prime p) :
    (positiveEquivariantReferenceCoordinateMap hp).deviation hp =
      ReferenceAffineOrbitCount.referenceMap hp := by sorry
