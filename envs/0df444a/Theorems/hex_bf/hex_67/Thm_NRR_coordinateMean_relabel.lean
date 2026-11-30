-- Prove2me | Theorems.hex_bf.hex_67.Thm_NRR_coordinateMean_relabel
-- name    : NRR.coordinateMean_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:06:52.4666+00:00
-- url     : https://prove2.me/theorems/bf67e02b-73fb-5384-b94e-8860dccfab92
-- title:
--   NRR: coordinate Mean relabel
-- statement:
--   Permutations preserve the coordinate mean.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/CoordinateDecomposition.lean#L125-L128
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/CoordinateDecomposition.lean#L125-L128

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

theorem NRR.coordinateMean_relabel
    (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    coordinateMean hn (fun i => v (σ.symm i)) = coordinateMean hn v := by sorry
