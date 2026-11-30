-- Prove2me | Theorems.hex_c3.hex_35.Thm_NRR_PrimeConfigurationModel_scaledReference_apply
-- name    : NRR.PrimeConfigurationModel.scaledReference_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:02.177448+00:00
-- url     : https://prove2.me/theorems/c33532a9-1785-508c-affd-85cdb32d5b0d
-- title:
--   Prime Configuration Model: scaled Reference apply
-- statement:
--   The Prime Configuration Model construction uses the scaled Reference apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L97-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L97-L99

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

theorem NRR.PrimeConfigurationModel.scaledReference_apply
    (M : PrimeConfigurationModel hp) (x : M.Point) (i : Fin p) :
    M.scaledReference x i = M.referenceScale x * M.reference x i := by sorry

attribute [defeq] NRR.PrimeConfigurationModel.scaledReference_apply
