-- Prove2me | Theorems.hex_55.hex_22.Thm_NRR_PrimeConfigurationModel_augmentedReference_left_mem_negative
-- name    : NRR.PrimeConfigurationModel.augmentedReference_left_mem_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:32:04.978044+00:00
-- url     : https://prove2.me/theorems/5522b127-d09a-557c-a0d2-b59605c8bf11
-- title:
--   Prime Configuration Model: augmented Reference left mem negative
-- statement:
--   The Prime Configuration Model construction uses the augmented Reference left mem negative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L199-L206
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L199-L206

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

theorem NRR.PrimeConfigurationModel.augmentedReference_left_mem_negative
    (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.augmentedReference (x, SignedInterval.left) ∈ negativeOrthant p := by sorry
