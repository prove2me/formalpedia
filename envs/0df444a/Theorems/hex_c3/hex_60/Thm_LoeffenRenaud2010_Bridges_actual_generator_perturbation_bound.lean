-- Prove2me | Theorems.hex_c3.hex_60.Thm_LoeffenRenaud2010_Bridges_actual_generator_perturbation_bound
-- name    : LoeffenRenaud2010.Bridges.actual_generator_perturbation_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:23:29.180683+00:00
-- url     : https://prove2.me/theorems/c3607edd-d39e-5e63-a393-869230ef5c12
-- title:
--   A uniform C² approximation controls the full discounted generator
-- statement:
--   Combine the common short and long jump residual envelope with the Gaussian, drift and discount errors.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal ContDiff
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_generator_perturbation_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (w f : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (hf : ContDiff ℝ 2 f)
    (q ε B x : ℝ) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hx : x ≤ B)
    (h₀ : ∀ t ≤ B, |f t-w t| ≤ ε)
    (h₁ : ∀ t ≤ B, |deriv f t-deriv w t| ≤ ε)
    (h₂ : ∀ t ≤ B, |deriv (deriv f) t-deriv (deriv w) t| ≤ ε)
    (hIw : X.GeneratorIntegrable w x) :
    X.GeneratorIntegrable f x ∧
    X.generator f x-q*f x ≤ X.generator w x-q*w x +
      ε*(X.σ^2/2 + |X.c| + 2*(∫ y in Iio (0:ℝ), min 1 (y^2) ∂X.ν) + q) := by
  sorry
