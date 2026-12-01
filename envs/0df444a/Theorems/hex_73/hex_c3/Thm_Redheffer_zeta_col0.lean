-- Prove2me | Theorems.hex_73.hex_c3.Thm_Redheffer_zeta_col0
-- name    : Redheffer.zeta_col0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:31.940765+00:00
-- url     : https://prove2.me/theorems/73c33028-e2fd-5642-8877-666dd884d984
-- title:
--   Redheffer: zeta col0
-- statement:
--   La columna 0 de ζ es e₀: solo la fila 0 vale 1 (porque i+1 ∣ 1 ⟺ i=0).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L75-L85
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L75-L85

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

theorem Redheffer.zeta_col0 (N : ℕ) (i : Fin (N + 1)) :
    zeta (N + 1) i 0 = (if i = 0 then 1 else 0) := by sorry
