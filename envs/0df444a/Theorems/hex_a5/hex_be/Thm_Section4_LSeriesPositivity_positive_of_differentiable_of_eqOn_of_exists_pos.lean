-- Prove2me | Theorems.hex_a5.hex_be.Thm_Section4_LSeriesPositivity_positive_of_differentiable_of_eqOn_of_exists_pos
-- name    : Section4.LSeriesPositivity.positive_of_differentiable_of_eqOn_of_exists_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:08.606348+00:00
-- url     : https://prove2.me/theorems/a5be5af0-7bd9-4001-8d09-d6ab9f6eb34b
-- title:
--   LSeries Positivity: positive of differentiable of eq On of exists pos
-- statement:
--   Analytic continuation of `positive_of_exists_pos`.  This generalizes
--   `LSeries.positive_of_differentiable_of_eqOn` from positivity at index `1` to positivity at an
--   arbitrary nonzero index.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/LSeriesPositivity.lean#L32-L49
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/LSeriesPositivity.lean#L32-L49

import Mathlib.NumberTheory.LSeries.Positivity
import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity
set_option autoImplicit false
open Filter Set
open scoped ComplexOrder
open Section4 Section4.LSeriesPositivity

theorem Section4.LSeriesPositivity.positive_of_differentiable_of_eqOn_of_exists_pos {a : ℕ → ℂ} (ha₀ : 0 ≤ a)
    (ha_pos : ∃ n, n ≠ 0 ∧ 0 < a n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {x : ℝ} (hx : LSeries.abscissaOfAbsConv a ≤ x)
    (hf' : {s | x < s.re}.EqOn f (_root_.LSeries a)) (y : ℝ) :
    0 < f y := by sorry
