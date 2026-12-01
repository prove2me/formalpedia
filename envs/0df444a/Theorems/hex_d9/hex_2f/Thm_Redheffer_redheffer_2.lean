-- Prove2me | Theorems.hex_d9.hex_2f.Thm_Redheffer_redheffer_2
-- name    : Redheffer.redheffer_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:07:43.541926+00:00
-- url     : https://prove2.me/theorems/d92f5e28-0251-5512-ae7a-420408d73c9b
-- title:
--   Redheffer: redheffer 2
-- statement:
--   The Redheffer construction uses the redheffer 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L281-L281
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L281-L281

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

theorem Redheffer.redheffer_2 : (redheffer 2).det = mertens 2 := by sorry
