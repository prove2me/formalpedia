-- Prove2me | Theorems.hex_65.hex_7f.Thm_SmithLCM_diagR_mul_zetaR
-- name    : SmithLCM.diagR_mul_zetaR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:08.04149+00:00
-- url     : https://prove2.me/theorems/657f4f2d-8ca9-5485-ae60-6b57205025b3
-- title:
--   Smith LCM: diag R mul zeta R
-- statement:
--   The Smith LCM construction uses the diag R mul zeta R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L73-L86
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L73-L86

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.diagR_mul_zetaR (N : ℕ) (g : ℕ → R) (d j : Fin N) :
    (diagR N g * zetaR (R := R) N) d j
      = if (d : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((d : ℕ) + 1) else 0 := by sorry
