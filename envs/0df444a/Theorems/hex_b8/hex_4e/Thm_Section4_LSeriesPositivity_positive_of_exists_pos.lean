-- Prove2me | Theorems.hex_b8.hex_4e.Thm_Section4_LSeriesPositivity_positive_of_exists_pos
-- name    : Section4.LSeriesPositivity.positive_of_exists_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:48:01.235485+00:00
-- url     : https://prove2.me/theorems/b84eb8af-9b01-444f-84f5-3711cfe9677e
-- title:
--   LSeries Positivity: positive of exists pos
-- statement:
--   Strict positivity of an L-series in its half-plane of absolute convergence only needs one
--   strictly positive coefficient at a nonzero index.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/LSeriesPositivity.lean#L18-L27
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/LSeriesPositivity.lean#L18-L27

import Mathlib.NumberTheory.LSeries.Positivity
import Definitions.hex_f8.hex_1a.Def_Section4_LSeriesPositivity
set_option autoImplicit false
open Filter Set
open scoped ComplexOrder
open Section4 Section4.LSeriesPositivity

theorem Section4.LSeriesPositivity.positive_of_exists_pos {a : ℕ → ℂ} (ha₀ : 0 ≤ a)
    (ha_pos : ∃ n, n ≠ 0 ∧ 0 < a n) {x : ℝ}
    (hx : LSeries.abscissaOfAbsConv a < x) :
    0 < _root_.LSeries a x := by sorry
