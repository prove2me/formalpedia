-- Prove2me | Theorems.hex_bf.hex_41.Thm_Kyprianou_Ch05_volumeZeroOfFiniteIntervalCoversV1
-- name    : Kyprianou.Ch05.volumeZeroOfFiniteIntervalCoversV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:33:39.141509+00:00
-- url     : https://prove2.me/theorems/bf4154f6-f1c3-5e42-8c1e-1deb9473cc2e
-- title:
--   Lebesgue nullity from finite interval covers
-- statement:
--   Use finite subadditivity and choose a positive budget strictly smaller than the hypothesised positive outer measure.
-- source:
--   Kyprianou (2006), Exercise 5.9; supporting lemma for M25.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.volumeZeroOfFiniteIntervalCoversV1
    (K : Set ℝ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (n : ℕ) (a b : Fin n → ℝ),
        K ⊆ ⋃ i, Icc (a i) (b i) ∧
        (∑ i, volume (Icc (a i) (b i))) ≤ ε) :
    volume K = 0 := by sorry
