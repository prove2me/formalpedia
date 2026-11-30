-- Prove2me | Theorems.hex_c1.hex_38.Thm_NRR_PrimeConfigurationModel_augmentedReference_right_mem_positive
-- name    : NRR.PrimeConfigurationModel.augmentedReference_right_mem_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:06.06969+00:00
-- url     : https://prove2.me/theorems/c138f949-4446-51a3-8d5e-e7c3cf30d067
-- title:
--   Prime Configuration Model: augmented Reference right mem positive
-- statement:
--   The Prime Configuration Model construction uses the augmented Reference right mem positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L208-L215
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L208-L215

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

theorem NRR.PrimeConfigurationModel.augmentedReference_right_mem_positive
    (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.augmentedReference (x, SignedInterval.right) ∈ positiveOrthant p := by sorry
