-- Prove2me | Theorems.hex_88.hex_cf.Thm_NRR_PrimeConfigurationModel_abs_reference_le_l1
-- name    : NRR.PrimeConfigurationModel.abs_reference_le_l1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:39.50929+00:00
-- url     : https://prove2.me/theorems/88cfef6e-7f22-5321-9db6-041da508a70d
-- title:
--   Prime Configuration Model: abs reference le l1
-- statement:
--   The Prime Configuration Model construction uses the abs reference le l1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L77-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L77-L82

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

theorem NRR.PrimeConfigurationModel.abs_reference_le_l1
    (M : PrimeConfigurationModel hp) (x : M.Point) (i : Fin p) :
    |M.reference x i| ≤ M.referenceL1 x := by sorry
