-- Prove2me | Theorems.hex_9d.hex_74.Thm_NRR_primeSymmetrySubgroup_eq_alternating
-- name    : NRR.primeSymmetrySubgroup_eq_alternating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:18.520655+00:00
-- url     : https://prove2.me/theorems/9d7490c0-8d29-54f6-9b04-02f3f71ef81e
-- title:
--   NRR: prime Symmetry Subgroup eq alternating
-- statement:
--   The NRR construction uses the prime Symmetry Subgroup eq alternating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L51-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean#L51-L55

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

theorem NRR.primeSymmetrySubgroup_eq_alternating
    (hp : Nat.Prime p) (h2 : p ≠ 2) :
    primeSymmetrySubgroup hp = alternatingGroup (Fin p) := by sorry
