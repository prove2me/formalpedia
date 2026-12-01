-- Prove2me | Theorems.hex_7b.hex_50.Thm_Smith_diagG_mul_zeta
-- name    : Smith.diagG_mul_zeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:02.453431+00:00
-- url     : https://prove2.me/theorems/7b505d6c-80cf-5e26-b09d-0ca0935dcba1
-- title:
--   Smith: diag G mul zeta
-- statement:
--   The Smith construction uses the diag G mul zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L156-L168
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L156-L168

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.diagG_mul_zeta (N : ℕ) (g : ℕ → ℤ) (d j : Fin N) :
    (diagG N g * zeta N) d j = if (d : ℕ) + 1 ∣ (j : ℕ) + 1 then g ((d : ℕ) + 1) else 0 := by sorry
