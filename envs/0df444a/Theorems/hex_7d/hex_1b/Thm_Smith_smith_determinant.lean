-- Prove2me | Theorems.hex_7d.hex_1b.Thm_Smith_smith_determinant
-- name    : Smith.smith_determinant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:07:58.346171+00:00
-- url     : https://prove2.me/theorems/7d1b669a-75f7-55f0-bc82-74b22dc08ca0
-- title:
--   Smith: smith determinant
-- statement:
--   EL TEOREMA DE SMITH (1875), CERRADO, para TODO N≥1, sin hipótesis:
--       det(gcd(i,j))_{i,j=1}^N = φ(1)·φ(2)···φ(N).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L131-L135
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L131-L135

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smith_determinant (N : ℕ) :
    (smith N).det = ∏ i : Fin N, (Nat.totient ((i : ℕ) + 1) : ℤ) := by sorry
