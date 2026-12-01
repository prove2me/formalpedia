-- Prove2me | Theorems.hex_ad.hex_81.Thm_Redheffer_redheffer_pesada
-- name    : Redheffer.redheffer_pesada
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:07:47.987898+00:00
-- url     : https://prove2.me/theorems/ad8124ec-d0cc-5297-bcc8-596cc8f6fd34
-- title:
--   Redheffer: redheffer pesada
-- statement:
--   det(ζ con columna 0 = (1,2,…,N+1) en vez de todo-unos) = Σ k·μ(k), para
--       TODO N — instancia NUEVA de `crux_general` con u(j)=j+1: nadie había
--       usado `crux_general` con una u distinta de todo-unos hasta ahora.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L303-L309
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L303-L309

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

theorem Redheffer.redheffer_pesada (N : ℕ) :
    ((zeta (N + 1)).updateCol 0 (fun i => (i : ℤ) + 1)).det = mertens_pesada (N + 1) := by sorry
