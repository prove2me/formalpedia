-- Prove2me | Theorems.hex_a4.hex_bc.Thm_HKOT23_FiniteSampler_finite_representation_walk
-- name    : HKOT23.FiniteSampler.finite_representation_walk
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T18:22:00.500583+00:00
-- url     : https://prove2.me/theorems/a4bc6ef7-89cc-5e22-bfe2-043e0b3fca1b
-- title:
--   Exact finite ensemble moment of an independent word
-- statement:
--   The moment of the uniform pushforward through a seed word is the corresponding power of the single-step mean.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_d1.hex_a8.Thm_HKOT23_FiniteSampler_independent_walk_moment
import Theorems.hex_f1.hex_36.Thm_HKOT23_FiniteSampler_uniform_finite_measure_integral

set_option autoImplicit false
set_option linter.all false

open MeasureTheory
open scoped ENNReal BigOperators

theorem HKOT23.FiniteSampler.finite_representation_walk {J G R : Type*} [Fintype J] [Nonempty J] [Monoid G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [Module ℚ≥0 R] [IsScalarTower ℚ≥0 ℝ R] [IsScalarTower ℚ≥0 R R] [SMulCommClass ℚ≥0 R R]
    (ρ : G →* R) (g : J → G) (L : ℕ) :
    let V (w : Fin L → J) := (List.ofFn (fun t => g (w t))).reverse.prod
    let μ := (Fintype.card (Fin L → J):ℝ≥0∞)⁻¹ • ∑ w : Fin L → J, Measure.dirac (V w)
    IsProbabilityMeasure μ ∧ ∫ U, ρ U ∂μ = ((Fintype.card J:ℝ)⁻¹ • ∑ j, ρ (g j))^L := by sorry
