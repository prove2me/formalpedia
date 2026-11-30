-- Prove2me | Theorems.hex_4b.hex_8f.Thm_NRR_coordinate_eq_zero_iff
-- name    : NRR.coordinate_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:52.579186+00:00
-- url     : https://prove2.me/theorems/4b8f749c-0dde-5557-b408-38dd95e8563c
-- title:
--   NRR: coordinate eq zero iff
-- statement:
--   A coordinate vector vanishes iff both its deviation and mean vanish.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/CoordinateDecomposition.lean#L113-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/CoordinateDecomposition.lean#L113-L122

import Definitions.hex_34.hex_d1.Def_NRR_PrimeModel_ZeroSumAlgebra
import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {n : ℕ}

theorem NRR.coordinate_eq_zero_iff (hn : 0 < n) (v : Fin n → ℝ) :
    v = 0 ↔ coordinateDeviation hn v = 0 ∧ coordinateMean hn v = 0 := by sorry
