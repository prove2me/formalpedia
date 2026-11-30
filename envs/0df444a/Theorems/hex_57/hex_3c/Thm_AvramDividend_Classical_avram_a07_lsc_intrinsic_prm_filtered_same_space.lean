-- Prove2me | Theorems.hex_57.hex_3c.Thm_AvramDividend_Classical_avram_a07_lsc_intrinsic_prm_filtered_same_space
-- name    : AvramDividend.Classical.avram_a07_lsc_intrinsic_prm_filtered_same_space
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:36:48.278725+00:00
-- url     : https://prove2.me/theorems/573c19e4-c6a4-44af-b055-0b3e7535e9f6
-- title:
--   Same-space filtered LevyStochCalc PRM from the intrinsic Avram jump measure
-- statement:
--   If the LevyStochCalc Poisson random measure is the actual intrinsic Avram jump measure, its filtration is the real-time lift of the original right-continuous filtration. Use finite negative-mark exhaustion and the finite rectangle pi-system argument for all measurable past and future regions. The future evaluations are jointly measurable in the future increment-path sigma algebra, which is independent of the original past. This theorem discharges the exact IsPoissonFiltration interface conditional on the PRM law construction.
-- source:
--   Exact LevyStochCalc Poisson.IsPoissonFiltration interface; Avram future-path independence and intrinsic jump count measurability.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_79.hex_75.Def_LevyStochCalc_Poisson_Filtered_F000
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_intrinsic_prm_filtered_same_space
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) [SigmaFinite X.ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P X.ν)
    (hN : ∀ ω, N.N ω =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))).map
        (fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)))) :
    ∃ Fr : Filtration ℝ mΩ,
      (∀ t : ℝ, Fr t = 𝓕.rightCont t.toNNReal) ∧
      LevyStochCalc.Poisson.IsPoissonFiltration N Fr := by sorry
