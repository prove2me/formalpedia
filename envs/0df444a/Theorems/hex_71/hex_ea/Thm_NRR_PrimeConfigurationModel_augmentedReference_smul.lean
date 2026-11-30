-- Prove2me | Theorems.hex_71.hex_ea.Thm_NRR_PrimeConfigurationModel_augmentedReference_smul
-- name    : NRR.PrimeConfigurationModel.augmentedReference_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:31:31.64063+00:00
-- url     : https://prove2.me/theorems/71ea59cd-1bbc-5a96-a3f9-2087661e96fa
-- title:
--   Prime Configuration Model: augmented Reference smul
-- statement:
--   The Prime Configuration Model construction uses the augmented Reference smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L144-L151
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L144-L151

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

theorem NRR.PrimeConfigurationModel.augmentedReference_smul
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (z : M.Point × SignedInterval) :
    M.augmentedReference (M.smulPointInterval g z) =
      g • M.augmentedReference z := by sorry
