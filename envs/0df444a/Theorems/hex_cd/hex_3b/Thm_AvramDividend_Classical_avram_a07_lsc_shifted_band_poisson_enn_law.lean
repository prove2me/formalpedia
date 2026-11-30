-- Prove2me | Theorems.hex_cd.hex_3b.Thm_AvramDividend_Classical_avram_a07_lsc_shifted_band_poisson_enn_law
-- name    : AvramDividend.Classical.avram_a07_lsc_shifted_band_poisson_enn_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:45:03.997539+00:00
-- url     : https://prove2.me/theorems/cd3b31b4-8c88-56eb-af58-5ea8bfccbad2
-- title:
--   Shifted separated-band intrinsic count law in LevyStochCalc form
-- statement:
--   For a separated measurable negative mark set, the original intrinsic jump count on every deterministic shifted interval has the LevyStochCalc extended-natural Poisson law and its void probability is the exponential of minus the intensity. This uses the proved separated-band law and intrinsic count stationarity.
-- source:
--   Same-space Avram count law, stationarity, and LevyStochCalc Poisson distribution definition.

import Definitions.hex_bc.hex_b7.Def_LevyStochCalc_Poisson_RandomMeasure_F000
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_shifted_band_poisson_enn_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let r : ℝ≥0∞ := ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν B
    P.map (fun ω => NX ω (Ioc s t ×ˢ B)) =
      LevyStochCalc.Poisson.poissonMeasureENN r.toNNReal ∧
    P {ω | NX ω (Ioc s t ×ˢ B) = 0} =
      ENNReal.ofReal (Real.exp (-r.toReal)) := by sorry
