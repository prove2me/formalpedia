-- Prove2me | Theorems.hex_90.hex_6b.Thm_NRR_PrimeConfigurationModel_scaledReference_smul
-- name    : NRR.PrimeConfigurationModel.scaledReference_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:19:12.835008+00:00
-- url     : https://prove2.me/theorems/906b777a-cea7-5e94-92be-d694f41acdf0
-- title:
--   Prime Configuration Model: scaled Reference smul
-- statement:
--   The Prime Configuration Model construction uses the scaled Reference smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L101-L108
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L101-L108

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

theorem NRR.PrimeConfigurationModel.scaledReference_smul
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.scaledReference (g • x) = g • M.scaledReference x := by sorry
