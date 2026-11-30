-- Prove2me | Theorems.hex_9d.hex_d3.Thm_NRR_coordinateDeviation_relabel
-- name    : NRR.coordinateDeviation_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:03.131888+00:00
-- url     : https://prove2.me/theorems/9dd32159-f34c-59bc-bf7a-a833e5f740f8
-- title:
--   NRR: coordinate Deviation relabel
-- statement:
--   Mean subtraction commutes with relabelling.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/CoordinateDecomposition.lean#L131-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/CoordinateDecomposition.lean#L131-L138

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

theorem NRR.coordinateDeviation_relabel
    (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    coordinateDeviation hn (fun i => v (σ.symm i)) =
      ZeroSum.relabel σ (coordinateDeviation hn v) := by sorry
