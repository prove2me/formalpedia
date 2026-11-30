-- Prove2me | Theorems.hex_be.hex_3c.Thm_NRR_AAK_negativeReferenceCoordinateMap_global_neg
-- name    : NRR.AAK.negativeReferenceCoordinateMap_global_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:30:30.934368+00:00
-- url     : https://prove2.me/theorems/be3c325a-9783-5a99-b4d5-b3707d17b909
-- title:
--   AAK: negative Reference Coordinate Map global neg
-- statement:
--   The AAK construction uses the negative Reference Coordinate Map global neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L38-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/NegativeReferenceCoordinateMap.lean#L38-L57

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

theorem NRR.AAK.negativeReferenceCoordinateMap_global_neg
    (hp : Nat.Prime p) :
    ∀ x : Realization p, ∀ i : Fin p,
      (negativeReferenceCoordinateMap hp).globalValue x i < 0 := by sorry
