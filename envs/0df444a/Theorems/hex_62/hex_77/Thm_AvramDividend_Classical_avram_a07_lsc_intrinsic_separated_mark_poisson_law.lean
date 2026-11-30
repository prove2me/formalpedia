-- Prove2me | Theorems.hex_62.hex_77.Thm_AvramDividend_Classical_avram_a07_lsc_intrinsic_separated_mark_poisson_law
-- name    : AvramDividend.Classical.avram_a07_lsc_intrinsic_separated_mark_poisson_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:06:38.380679+00:00
-- url     : https://prove2.me/theorems/62774656-2798-53db-984a-a82c208ebd72
-- title:
--   Poisson count law of the original intrinsic separated negative-mark band
-- statement:
--   The actual intrinsic jump count on a separated measurable negative-mark band has the Poisson law with its true Lévy rate, on the original probability space. The all-activity binomial law for occupied cells, finite-band quadratic occupancy and collision estimates, and count convergence in probability imply convergence of every singleton mass to the Poisson mass.
-- source:
--   Lévy jump count law by finite-band rare-cell binomial limit.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_intrinsic_separated_mark_poisson_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) :
    let N : Ω → ℝ≥0∞ := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 T ×ˢ B)
    ∃ (K : Ω → ℕ) (r : ℝ≥0), Measurable K ∧ HasLaw K (poissonMeasure r) P ∧
      (∀ᵐ ω ∂P, N ω = (K ω : ℝ≥0∞)) ∧
      (r : ℝ≥0∞) = (T : ℝ≥0∞) * X.ν B := by sorry
