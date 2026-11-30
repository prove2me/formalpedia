-- Prove2me | Theorems.hex_58.hex_b6.Thm_NRR_PrimeConfigurationModel_scaledReference_eq_zero_iff
-- name    : NRR.PrimeConfigurationModel.scaledReference_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:12.737799+00:00
-- url     : https://prove2.me/theorems/58b66b99-28ba-5193-b9ae-f237d18c28ea
-- title:
--   Prime Configuration Model: scaled Reference eq zero iff
-- statement:
--   The Prime Configuration Model construction uses the scaled Reference eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L167-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L167-L180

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

theorem NRR.PrimeConfigurationModel.scaledReference_eq_zero_iff
    (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.scaledReference x = 0 ↔ M.reference x = 0 := by sorry
