-- Prove2me | Theorems.hex_8d.hex_54.Thm_Redheffer_redheffer_general
-- name    : Redheffer.redheffer_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:02:01.016003+00:00
-- url     : https://prove2.me/theorems/8d547963-c38a-52d3-96b1-e24d9e670c01
-- title:
--   Redheffer: redheffer general
-- statement:
--   EL TEOREMA GENERAL, SIN HIPÓTESIS NI RANGO: det(A_n) = M(n) para TODO n≥1.
--       Cierra la identidad de Redheffer (1977) por completo — hasta donde sabe
--       TRINITY, la primera vez formalizada en un asistente de pruebas.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L255-L262
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L255-L262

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

theorem Redheffer.redheffer_general (N : ℕ) : (redheffer (N + 1)).det = mertens (N + 1) := by sorry
