-- Prove2me | Theorems.hex_69.hex_89.Thm_SmithLCM_lcmMat_eq
-- name    : SmithLCM.lcmMat_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:16.553231+00:00
-- url     : https://prove2.me/theorems/6989fbdf-40d7-5900-ac6e-9e382e696581
-- title:
--   Smith LCM: lcm Mat eq
-- statement:
--   **La factorización que lo reduce todo a Smith**: `lcm(i,j) = i · (1/gcd(i,j)) · j`,
--       que no es más que `lcm·gcd = i·j` dividido por el gcd.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L174-L190
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L174-L190

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.lcmMat_eq (N : ℕ) :
    lcmMat N = diagId N * smithR N (fun m => (1 : ℚ) / m) * diagId N := by sorry
