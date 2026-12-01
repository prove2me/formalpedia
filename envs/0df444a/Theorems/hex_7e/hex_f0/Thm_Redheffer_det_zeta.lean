-- Prove2me | Theorems.hex_7e.hex_f0.Thm_Redheffer_det_zeta
-- name    : Redheffer.det_zeta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:00.961055+00:00
-- url     : https://prove2.me/theorems/7ef0637f-ae8d-57b2-996c-e82713d5c30d
-- title:
--   Redheffer: det zeta
-- statement:
--   BACKBONE (general, todo n): det(ζ_n) = 1.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L64-L66
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L64-L66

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

theorem Redheffer.det_zeta (N : ℕ) : (zeta N).det = 1 := by sorry
