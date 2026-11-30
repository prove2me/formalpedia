-- Prove2me | Theorems.hex_87.hex_7a.Thm_NRR_PrimeConfigurationModel_augmentedReference_eq_zero_iff
-- name    : NRR.PrimeConfigurationModel.augmentedReference_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:31:50.000311+00:00
-- url     : https://prove2.me/theorems/877a7f8c-1577-5b43-ad07-e2bf59156926
-- title:
--   Prime Configuration Model: augmented Reference eq zero iff
-- statement:
--   The Prime Configuration Model construction uses the augmented Reference eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L182-L197
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L182-L197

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

theorem NRR.PrimeConfigurationModel.augmentedReference_eq_zero_iff
    (M : PrimeConfigurationModel hp) (z : M.Point × SignedInterval) :
    M.augmentedReference z = 0 ↔
      M.reference z.1 = 0 ∧ z.2 = SignedInterval.center := by sorry
