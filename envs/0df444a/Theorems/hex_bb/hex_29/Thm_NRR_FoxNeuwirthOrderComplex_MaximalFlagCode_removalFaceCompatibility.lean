-- Prove2me | Theorems.hex_bb.hex_29.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_removalFaceCompatibility
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.removalFaceCompatibility
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:30.392122+00:00
-- url     : https://prove2.me/theorems/bb2941dd-fd9c-5d6b-aa2b-86729642d0b7
-- title:
--   Maximal Flag Code: removal Face Compatibility
-- statement:
--   The Maximal Flag Code construction uses the removal Face Compatibility property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L539-L556
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L539-L556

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.removalFaceCompatibility (hp : Nat.Prime p) :
    RemovalFaceCompatibility hp (toSimplex hp) := by sorry
