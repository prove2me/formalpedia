-- Prove2me | Theorems.hex_71.hex_f3.Thm_Smith_smith_eq_factorizacion
-- name    : Smith.smith_eq_factorizacion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:53.769185+00:00
-- url     : https://prove2.me/theorems/71f35c37-1ee3-5302-a41b-28970c2f4f6c
-- title:
--   Smith: smith eq factorizacion
-- statement:
--   LA FACTORIZACIÓN MATRICIAL: S = ζᵀ · diag(φ) · ζ. El corazón de la prueba
--       clásica de Smith, para TODO N.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L121-L123
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L121-L123

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smith_eq_factorizacion (N : ℕ) :
    smith N = (zeta N)ᵀ * (diagPhi N * zeta N) := by sorry
