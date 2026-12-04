-- Prove2me | Theorems.hex_64.hex_03.Thm_Kyprianou_Ch07_cosineCompensatedBoundsForceIntegrabilityV1
-- name    : Kyprianou.Ch07.cosineCompensatedBoundsForceIntegrabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:11:23.850022+00:00
-- url     : https://prove2.me/theorems/640347d8-636c-54c0-bfa6-29b50903a0e7
-- title:
--   Bounded cosine-compensated integrals imply local integrability
-- statement:
--   For a nonnegative measurable function on a zero-centred real frequency interval of radius at most pi, suppose all its integer cosine-compensated integrands are integrable and their integrals are uniformly bounded. Then the uncompensated function is integrable on the interval.
-- source:
--   Kyprianou (2006), Theorem 7.4; cosine Cesaro averages and Fatou.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open Filter MeasureTheory Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.cosineCompensatedBoundsForceIntegrabilityV1
    (R : ℝ → ℝ) (hR : Measurable R) (hpos : ∀ θ, 0 ≤ R θ)
    (δ : ℝ) (hδ : δ ≤ Real.pi) (C : ℝ)
    (hI : ∀ j : ℕ, IntegrableOn (fun θ => (1-Real.cos (θ*(j:ℝ)))*R θ) (Ioo (-δ) δ) volume)
    (hC : ∀ j : ℕ, (∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*(j:ℝ)))*R θ) ≤ C) :
    IntegrableOn R (Ioo (-δ) δ) volume := by
  sorry
