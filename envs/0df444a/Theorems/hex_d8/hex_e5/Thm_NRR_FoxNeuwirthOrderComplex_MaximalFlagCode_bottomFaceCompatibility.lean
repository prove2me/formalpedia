-- Prove2me | Theorems.hex_d8.hex_e5.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_bottomFaceCompatibility
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomFaceCompatibility
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:29.689138+00:00
-- url     : https://prove2.me/theorems/d8e5b5f6-6c12-548e-ba44-bae4d7085477
-- title:
--   Maximal Flag Code: bottom Face Compatibility
-- statement:
--   The Maximal Flag Code construction uses the bottom Face Compatibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L520-L537
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L520-L537

import Definitions.hex_d5.hex_d5.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagCode
import Definitions.hex_85.hex_31.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagBridge
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.bottomFaceCompatibility (hp : Nat.Prime p) :
    BottomFaceCompatibility hp (toSimplex hp) := by sorry
