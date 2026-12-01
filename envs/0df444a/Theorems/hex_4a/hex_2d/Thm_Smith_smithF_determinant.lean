-- Prove2me | Theorems.hex_4a.hex_2d.Thm_Smith_smithF_determinant
-- name    : Smith.smithF_determinant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:16.780149+00:00
-- url     : https://prove2.me/theorems/4a2dd179-7089-5338-9a16-3f293784b8d8
-- title:
--   Smith: smith F determinant
-- statement:
--   SMITH GENERALIZADO, CERRADO: si f(n) = Σ_{d∣n} g(d) para todo n≥1, entonces
--       det(f(gcd(i,j)))_{i,j=1}^N = g(1)·g(2)···g(N). Smith 1875 es el caso f=id,
--       g=φ; hay muchos más (ver los corolarios abajo).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L228-L235
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L228-L235

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smithF_determinant (N : ℕ) (f g : ℕ → ℤ)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    (smithF N f).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by sorry
