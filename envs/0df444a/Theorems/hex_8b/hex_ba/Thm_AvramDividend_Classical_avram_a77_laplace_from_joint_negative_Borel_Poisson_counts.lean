-- Prove2me | Theorems.hex_8b.hex_ba.Thm_AvramDividend_Classical_avram_a77_laplace_from_joint_negative_Borel_Poisson_counts
-- name    : AvramDividend.Classical.avram_a77_laplace_from_joint_negative_Borel_Poisson_counts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-22T21:17:59.913076+00:00
-- url     : https://prove2.me/theorems/8bbaf3a8-1597-478f-92d3-dbd8ccf6290e
-- title:
--   Original full negative-jump Laplace functional from all Borel Poisson count laws and finite-family spatial independence
-- statement:
--   A finite-activity original spectrally negative Lévy source has the exact full causal negative-jump Laplace expectation if its original marked counting measure is known to have the Poisson marginal law on every negative Borel set and joint independence on every finite family of spatially disjoint negative Borel mark sets. This isolates the Poisson random-measure Laplace-functional/monotone approximation theorem from the stochastic independence of physical marks. Marginal Poisson count laws alone do not suffice; joint spatial independence is an essential separate hypothesis.
-- source:
--   Rigorous reduction of original a77 f4b58008 to Proved negative Borel Poisson marginals and a new original source independent count frontier, preserving actual probability measure/finite activity and physical jump sum.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a77_laplace_from_joint_negative_Borel_Poisson_counts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (t : ℝ≥0) (θ : ℝ) (hθ : 0 ≤ θ)
    (J : Ω → ℝ) (hJMeas : Measurable J)
    (hJEq : J =ᵐ[P] fun ω =>
      ∑' u : ℝ≥0,
        if 0 < u ∧ u ≤ t then
          X.X u ω - Function.leftLim (fun z : ℝ≥0 => X.X z ω) u
        else 0)
    (hJoint : ∀ (n : ℕ) (B : Fin n → Set ℝ),
      (∀ i, MeasurableSet (B i)) →
      (∀ i, B i ⊆ Iio (0 : ℝ)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
        ((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u,
            X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
      iIndepFun (fun i : Fin n => fun ω : Ω =>
        NX ω (Ioc 0 t ×ˢ B i)) P)
    (hCountLaw : ∀ (B : Set ℝ), MeasurableSet B →
      B ⊆ Iio (0 : ℝ) →
      (let N : Ω → ℝ≥0∞ := fun ω =>
        ((Measure.count.restrict {u : ℝ≥0 |
          0 < u ∧ X.X u ω -
            Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
          (fun u : ℝ≥0 => (u,
            X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
            (Ioc 0 t ×ˢ B)
       ∃ (K : Ω → ℕ) (r : ℝ≥0),
         Measurable K ∧ HasLaw K (poissonMeasure r) P ∧
         (∀ᵐ ω ∂P, (K ω : ℝ) = (N ω).toReal) ∧
         (r : ℝ) = ((t : ℝ≥0∞) * X.ν B).toReal)) :
    (∫ ω, Real.exp (θ * J ω) ∂P) =
      Real.exp ((t : ℝ) *
        (∫ y in Iio (0 : ℝ), Real.exp (θ * y) - 1 ∂X.ν)) := by sorry
