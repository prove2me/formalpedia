-- Prove2me | Theorems.hex_58.hex_c9.Thm_NRR_PrimeSymmetry_toPerm_injective
-- name    : NRR.PrimeSymmetry.toPerm_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:21.364262+00:00
-- url     : https://prove2.me/theorems/58c940ef-c013-5fe9-b06f-3fd2be9c05c5
-- title:
--   Prime Symmetry: to Perm injective
-- statement:
--   The Prime Symmetry construction uses the to Perm injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L41-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L41-L43

import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open Equiv
variable {p : ℕ}

theorem NRR.PrimeSymmetry.toPerm_injective (hp : Nat.Prime p) :
    Function.Injective (PrimeSymmetry.toPerm hp) := by sorry
