-- Prove2me | Theorems.hex_bc.hex_88.Thm_Redheffer_range_a_Icc2
-- name    : Redheffer.range_a_Icc2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:45.579147+00:00
-- url     : https://prove2.me/theorems/bc888608-adf7-5c33-88c6-8cdfe400b464
-- title:
--   Redheffer: range a Icc2
-- statement:
--   The Redheffer construction uses the range a Icc2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L222-L225
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L222-L225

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

theorem Redheffer.range_a_Icc2 (N : ℕ) :
    (∑ i ∈ Finset.range N, (μ (i + 2) : ℤ)) = ∑ k ∈ Finset.Icc 2 (N + 1), (μ k : ℤ) := by sorry
