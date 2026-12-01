-- Prove2me | Theorems.hex_b8.hex_04.Thm_Smith_entrada_factorizacion
-- name    : Smith.entrada_factorizacion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:59.422032+00:00
-- url     : https://prove2.me/theorems/b8046d9e-be1d-55a9-9bac-6109ce8272d6
-- title:
--   Smith: entrada factorizacion
-- statement:
--   LA IDENTIDAD ENTRADA A ENTRADA: (ζᵀ · diagPhi · ζ)[i][j] = gcd(i+1,j+1).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L98-L117
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L98-L117

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.entrada_factorizacion (N : ℕ) (i j : Fin N) :
    ((zeta N)ᵀ * (diagPhi N * zeta N)) i j = smith N i j := by sorry
