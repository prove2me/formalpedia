-- Prove2me | Theorems.hex_bc.hex_36.Thm_RefractedLevy2010_Bridges_physicalJumpCompensation
-- name    : RefractedLevy2010.Bridges.physicalJumpCompensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:38:17.376716+00:00
-- url     : https://prove2.me/theorems/bc36208b-5d05-5bf5-bd12-835d816ac9a4
-- title:
--   Full negative-jump compensation for predictable nonnegative bounded-time rewards
-- statement:
--   Use the physical jump kernel and original predictable compensator measure. Lift measurable sample sections and apply Tonelli to recover the original clock-by-mark integral.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.physicalJumpCompensation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous] (T : ℝ≥0)
    (H : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)
    (hHm : Measurable[𝓕.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)] H)
    (hT : ∀ p, T < p.1.1 → H p = 0) :
    let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,X.X u ω-Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    (∫⁻ ω, ∫⁻ p, H ((p.1,ω),p.2) ∂(NX ω) ∂P) =
      ∫⁻ ω, ∫⁻ t, ∫⁻ z, H ((t,ω),z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂(((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal) ∂P  := by sorry
