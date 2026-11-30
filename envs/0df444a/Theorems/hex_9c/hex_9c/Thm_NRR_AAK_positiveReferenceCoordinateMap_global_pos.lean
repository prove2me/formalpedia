-- Prove2me | Theorems.hex_9c.hex_9c.Thm_NRR_AAK_positiveReferenceCoordinateMap_global_pos
-- name    : NRR.AAK.positiveReferenceCoordinateMap_global_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:25.332733+00:00
-- url     : https://prove2.me/theorems/9c9cf08a-f80d-5920-afa3-dcc468f6382d
-- title:
--   AAK: positive Reference Coordinate Map global pos
-- statement:
--   The AAK construction uses the positive Reference Coordinate Map global pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L73-L95
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/PositiveReferenceCoordinateMap.lean#L73-L95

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

theorem NRR.AAK.positiveReferenceCoordinateMap_global_pos
    (hp : Nat.Prime p) :
    ∀ x : Realization p, ∀ i : Fin p,
      0 < (positiveReferenceCoordinateMap hp).globalValue x i := by sorry
