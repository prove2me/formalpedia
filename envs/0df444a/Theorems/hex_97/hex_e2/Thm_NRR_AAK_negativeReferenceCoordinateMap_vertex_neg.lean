-- Prove2me | Theorems.hex_97.hex_e2.Thm_NRR_AAK_negativeReferenceCoordinateMap_vertex_neg
-- name    : NRR.AAK.negativeReferenceCoordinateMap_vertex_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:14.68728+00:00
-- url     : https://prove2.me/theorems/97e2ee93-6288-5542-bb60-4cf62fe9489f
-- title:
--   AAK: negative Reference Coordinate Map vertex neg
-- statement:
--   The AAK construction uses the negative Reference Coordinate Map vertex neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L31-L36
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L31-L36

import Definitions.hex_6e.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_PositiveReferenceCoordinateMap
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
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
open FoxNeuwirthOrderComplex
variable {p : Nat}

theorem NRR.AAK.negativeReferenceCoordinateMap_vertex_neg
    (hp : Nat.Prime p) :
    ∀ c i, (negativeReferenceCoordinateMap hp).vertexValue c i < 0 := by sorry
