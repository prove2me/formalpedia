-- Prove2me | Theorems.hex_71.hex_5d.Thm_NRR_AAK_positiveEquivariantReferenceIndex_eq_referenceIndex
-- name    : NRR.AAK.positiveEquivariantReferenceIndex_eq_referenceIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:08:39.433933+00:00
-- url     : https://prove2.me/theorems/715dcdf2-6b8c-506d-a362-0482be0b9c07
-- title:
--   AAK: positive Equivariant Reference Index eq reference Index
-- statement:
--   Positive local indices agree with S5 because the deviation is unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L294-L304
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantReferenceCoordinateMap.lean#L294-L304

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

theorem NRR.AAK.positiveEquivariantReferenceIndex_eq_referenceIndex
    (hp : Nat.Prime p) :
    AffinePrismObstruction.positiveIndex hp
      (positiveEquivariantReferenceCoordinateMap hp) =
      ReferenceAffineOrbitCount.referenceIndex hp := by sorry
