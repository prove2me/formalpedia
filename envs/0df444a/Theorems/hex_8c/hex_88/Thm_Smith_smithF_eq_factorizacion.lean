-- Prove2me | Theorems.hex_8c.hex_88.Thm_Smith_smithF_eq_factorizacion
-- name    : Smith.smithF_eq_factorizacion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:02.460173+00:00
-- url     : https://prove2.me/theorems/8c88cb50-983b-5354-9da1-b83a512bfdc5
-- title:
--   Smith: smith F eq factorizacion
-- statement:
--   The Smith construction uses the smith F eq factorizacion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L220-L223
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L220-L223

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smithF_eq_factorizacion (N : ℕ) (f g : ℕ → ℤ)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    smithF N f = (zeta N)ᵀ * (diagG N g * zeta N) := by sorry
