-- Prove2me | Theorems.hex_56.hex_0d.Thm_Redheffer_redheffer_eq
-- name    : Redheffer.redheffer_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:28.907691+00:00
-- url     : https://prove2.me/theorems/560dfe82-e4e4-5da5-9b3d-8b425b680940
-- title:
--   Redheffer: redheffer eq
-- statement:
--   La matriz de Redheffer es ζ con la primera columna puesta a TODO-UNOS.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L89-L97
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L89-L97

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

theorem Redheffer.redheffer_eq (N : ℕ) :
    redheffer (N + 1) = (zeta (N + 1)).updateCol 0 (fun _ => 1) := by sorry
