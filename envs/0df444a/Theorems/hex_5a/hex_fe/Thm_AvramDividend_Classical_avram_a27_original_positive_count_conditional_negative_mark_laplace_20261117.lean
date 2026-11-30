-- Prove2me | Theorems.hex_5a.hex_fe.Thm_AvramDividend_Classical_avram_a27_original_positive_count_conditional_negative_mark_laplace_20261117
-- name    : AvramDividend.Classical.avram_a27_original_positive_count_conditional_negative_mark_laplace_20261117
-- status  : Open
-- author  : @WillR
-- created : 2026-11-17T16:18:34.394171+00:00
-- url     : https://prove2.me/theorems/5afe9488-e30a-4c1f-b71f-0b7c4abb9548
-- title:
--   Original positive Poisson physical negative count cells have exact conditional mark Laplace factors
-- statement:
--   On the original Lévy probability space, give a single negative mark moment m with Poisson-integrable powers and exact exponent balance, and the conditional physical jump-sum Laplace cell identity for every strictly positive count k. The zero count cell is separately Proved.
-- source:
--   Original finite-activity marked-Poisson law restricted to positive-count events; original physical zero count Laplace cell a27 is Proved, permitting a sound reduction to this weaker source-probability obligation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a27_original_positive_count_conditional_negative_mark_laplace_20261117
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤) (hNu : X.ν ≠ 0)
    (t : ℝ≥0) (ht : 0 < t) (θ : ℝ) (hθ : 0 < θ)
    (J : Ω → ℝ) (hJMeas : Measurable J)
    (hJEq : J =ᵐ[P] fun ω =>
      ∑' u : ℝ≥0,
        if 0 < u ∧ u ≤ t then
          X.X u ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) u
        else 0)
    (K : Ω → ℕ) (r : ℝ≥0)
    (hK : Measurable K) (hLaw : HasLaw K (poissonMeasure r) P)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 t ×ˢ Iio (0 : ℝ))).toReal)
    (hRate : (r : ℝ) =
      ((t : ℝ≥0∞) * X.ν (Iio (0 : ℝ))).toReal) :
    ∃ m : ℝ,
      Integrable (fun k : ℕ => m ^ k) (poissonMeasure r) ∧
      (∀ k : ℕ, 0 < k →
        (∫ ω in {ω : Ω | K ω = k},
          Real.exp (θ * J ω) ∂P) =
          (poissonMeasure r).real {k} * m ^ k) ∧
      (r : ℝ) * (m - 1) =
        (t : ℝ) *
          (∫ y in Iio (0 : ℝ),
            Real.exp (θ * y) - 1 ∂X.ν) := by sorry
