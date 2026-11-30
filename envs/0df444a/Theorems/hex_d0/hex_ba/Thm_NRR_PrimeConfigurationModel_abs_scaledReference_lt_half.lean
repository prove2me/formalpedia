-- Prove2me | Theorems.hex_d0.hex_ba.Thm_NRR_PrimeConfigurationModel_abs_scaledReference_lt_half
-- name    : NRR.PrimeConfigurationModel.abs_scaledReference_lt_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:02.306426+00:00
-- url     : https://prove2.me/theorems/d0ba4434-d37a-5f09-b8cf-4708fc7579a4
-- title:
--   Prime Configuration Model: abs scaled Reference lt half
-- statement:
--   The Prime Configuration Model construction uses the abs scaled Reference lt half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L110-L121
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L110-L121

import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Definitions.hex_f5.hex_a3.Def_NRR_PrimeModel_AugmentedReference
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.abs_scaledReference_lt_half
    (M : PrimeConfigurationModel hp) (x : M.Point) (i : Fin p) :
    |M.scaledReference x i| < 1 / 2 := by sorry
