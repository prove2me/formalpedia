-- Prove2me | Theorems.hex_98.hex_cd.Thm_AvramDividend_Classical_avram_a07_lsc_real_kernel_support
-- name    : AvramDividend.Classical.avram_a07_lsc_real_kernel_support
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:27:22.694787+00:00
-- url     : https://prove2.me/theorems/98cdfb22-fe0d-5fba-84d5-b33e240ca8df
-- title:
--   Support of the real-time intrinsic jump measure on positive times and negative marks
-- statement:
--   The pushed-forward real-time jump measure is supported on positive time and strictly negative marks. The original count excludes time zero and uses only actual downward jumps. The proof uses the existing intrinsic negative-mark support theorem and the map/restrict identities.
-- source:
--   Original Avram spectrally negative path jump measure, transported to LevyStochCalc real time.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a07_lsc_real_kernel_support
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ω : Ω) :
    let M : Measure (ℝ × ℝ) :=
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u))).map
        (fun p : ℝ≥0 × ℝ => ((p.1 : ℝ), p.2)))
    M (Iic (0 : ℝ) ×ˢ univ) = 0 ∧ M (univ ×ˢ Ici (0 : ℝ)) = 0 := by sorry
