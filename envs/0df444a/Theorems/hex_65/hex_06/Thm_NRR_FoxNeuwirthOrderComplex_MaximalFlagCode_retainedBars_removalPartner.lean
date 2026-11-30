-- Prove2me | Theorems.hex_65.hex_06.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_retainedBars_removalPartner
-- name    : NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.retainedBars_removalPartner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:48:27.07904+00:00
-- url     : https://prove2.me/theorems/650630ca-4905-5594-a2ee-9acf9ded452c
-- title:
--   Maximal Flag Code: retained Bars removal Partner
-- statement:
--   Swapping adjacent removal times preserves every prefix except the intermediate one.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L485-L502
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagBridge.lean#L485-L502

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

theorem NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.retainedBars_removalPartner
    (hp : Nat.Prime p) (i : Fin (p - 2)) (z : Code p) (j : Fin p)
    (hj : j.1 ≠ i.1 + 1) :
    retainedBars (removalPartner hp i z) j = retainedBars z j := by sorry
