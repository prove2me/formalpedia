-- Prove2me | Theorems.hex_7f.hex_37.Thm_Redheffer_redheffer_de_crux
-- name    : Redheffer.redheffer_de_crux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:30.508157+00:00
-- url     : https://prove2.me/theorems/7f37c473-998d-5420-b3c1-998e2de1dfbd
-- title:
--   Redheffer: redheffer de crux
-- statement:
--   Con el crux dado, la identidad general se sigue en una línea.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L123-L127
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L123-L127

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

theorem Redheffer.redheffer_de_crux (N : ℕ)
    (crux : ((zeta (N + 1)).updateCol 0 (fun i => if i = 0 then 0 else 1)).det
              = mertens (N + 1) - 1) :
    (redheffer (N + 1)).det = mertens (N + 1) := by sorry
