-- Prove2me | Theorems.hex_8c.hex_55.Thm_NRR_PrimeSymmetry_toPerm_apply
-- name    : NRR.PrimeSymmetry.toPerm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:18.526951+00:00
-- url     : https://prove2.me/theorems/8c55ce9f-87f3-50b6-97b8-d2c32c18410c
-- title:
--   Prime Symmetry: to Perm apply
-- statement:
--   The Prime Symmetry construction uses the to Perm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L37-L39
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L37-L39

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

theorem NRR.PrimeSymmetry.toPerm_apply
    (hp : Nat.Prime p) (g : PrimeSymmetry hp) :
    PrimeSymmetry.toPerm hp g = (g : Equiv.Perm (Fin p)) := by sorry

attribute [defeq] NRR.PrimeSymmetry.toPerm_apply
