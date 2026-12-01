-- Prove2me | Theorems.hex_ba.hex_b9.Thm_SmithLCM_det_diagR
-- name    : SmithLCM.det_diagR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:13.464888+00:00
-- url     : https://prove2.me/theorems/bab98c1c-6b3e-5099-973c-16d4dced5685
-- title:
--   Smith LCM: det diag R
-- statement:
--   The Smith LCM construction uses the det diag R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L149-L151
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L149-L151

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.det_diagR (N : ℕ) (g : ℕ → R) :
    (diagR N g).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by sorry
