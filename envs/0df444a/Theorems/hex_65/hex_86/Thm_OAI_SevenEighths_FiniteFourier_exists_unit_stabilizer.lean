-- Prove2me | Theorems.hex_65.hex_86.Thm_OAI_SevenEighths_FiniteFourier_exists_unit_stabilizer
-- name    : OAI.SevenEighths.FiniteFourier.exists_unit_stabilizer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:54:21.743822+00:00
-- url     : https://prove2.me/theorems/6586be96-c3b6-4b6d-b5fe-dadbbfdc8e72
-- title:
--   Finite Fourier: exists unit stabilizer
-- statement:
--   The Finite Fourier construction uses the exists unit stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/FiniteFourier.lean#L72-L86
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/FiniteFourier.lean#L72-L86

import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ByContra
import Definitions.hex_52.hex_0f.Def_OAI_NumberTheory_DirichletL_FiniteFourier
set_option autoImplicit false
open OAI
open scoped BigOperators
open OAI.SevenEighths OAI.SevenEighths.FiniteFourier
noncomputable section
variable {R : Type*} [CommRing R] [Fintype R]

theorem OAI.SevenEighths.FiniteFourier.exists_unit_stabilizer (χ : MulChar R ℂ) (hχ : IsPrimitiveOnIdeals χ)
    {a : R} (ha : ¬ IsUnit a) :
    ∃ u : Rˣ, a * (u : R) = a ∧ χ (u : R) ≠ 1 := by sorry
