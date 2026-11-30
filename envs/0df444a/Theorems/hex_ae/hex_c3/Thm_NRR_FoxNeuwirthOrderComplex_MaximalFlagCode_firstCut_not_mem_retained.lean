-- Prove2me | Theorems.hex_ae.hex_c3.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_firstCut_not_mem_retained
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.firstCut_not_mem_retained
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:26.945114+00:00
-- url     : https://prove2.me/theorems/aec331d1-abe5-5467-ac56-c842028383e0
-- title:
--   Maximal Flag Code: first Cut not mem retained
-- statement:
--   The first removed bar is absent from every positive stage.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L428-L433
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L428-L433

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.firstCut_not_mem_retained
    (hp : Nat.Prime p) (z : Code p) {j : Fin p} (hj : 0 < j.1) :
    z.removal (firstRemovalStep hp) ∉ retainedBars z j := by sorry
