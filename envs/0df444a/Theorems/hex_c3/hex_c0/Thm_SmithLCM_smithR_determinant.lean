-- Prove2me | Theorems.hex_c3.hex_c0.Thm_SmithLCM_smithR_determinant
-- name    : SmithLCM.smithR_determinant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:16.201394+00:00
-- url     : https://prove2.me/theorems/c3c03b66-cf2e-5411-b923-e578d74420a7
-- title:
--   Smith LCM: smith R determinant
-- statement:
--   **Smith generalizado, sobre cualquier anillo conmutativo.**
--       Si `f(m) = Σ_{d|m} g(d)` entonces `det(f(gcd(i,j))) = g(1)···g(N)`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L155-L160
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCM.lean#L155-L160

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]

theorem SmithLCM.smithR_determinant (N : ℕ) (f g : ℕ → R)
    (hyp : ∀ m, 1 ≤ m → f m = ∑ d ∈ Nat.divisors m, g d) :
    (smithR N f).det = ∏ i : Fin N, g ((i : ℕ) + 1) := by sorry
