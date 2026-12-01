-- Prove2me | Theorems.hex_7e.hex_76.Thm_Redheffer_redheffer_reduccion
-- name    : Redheffer.redheffer_reduccion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:29.135363+00:00
-- url     : https://prove2.me/theorems/7e76c891-04cc-5839-a369-e58d1d46711c
-- title:
--   Redheffer: redheffer reduccion
-- statement:
--   LA REDUCCIÓN (kernel, general): det(A_n) = 1 + det(ζ'). Sale de la
--       linealidad del determinante en la columna (`det_updateCol_add`).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L102-L117
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L102-L117

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
set_option maxRecDepth 4000

theorem Redheffer.redheffer_reduccion (N : ℕ) :
    (redheffer (N + 1)).det
      = 1 + ((zeta (N + 1)).updateCol 0 (fun i => if i = 0 then 0 else 1)).det := by sorry
