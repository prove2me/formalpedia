-- Prove2me | Theorems.hex_9f.hex_3b.Thm_RefractedLevy2010_Bridges_unboundedJumpCompensation
-- name    : RefractedLevy2010.Bridges.unboundedJumpCompensation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:45:30.257822+00:00
-- url     : https://prove2.me/theorems/9f3b92b5-d455-52fb-810e-326a85c39948
-- title:
--   Full-horizon predictable nonnegative physical jump compensation
-- statement:
--   Apply the bounded-horizon compensation identity to increasing cutoffs. The intrinsic jump kernel and Lebesgue time allow monotone convergence on both sides.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Kyprianou.Ch08
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.unboundedJumpCompensation {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (H : ((ℝ≥0 × Ω) × ℝ) → ℝ≥0∞)
    (hHm : Measurable[𝓕.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)] H)
    (hH : Measurable H) :
    let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω-
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
        (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
    (∫⁻ ω, ∫⁻ p, H ((p.1,ω),p.2) ∂NX ω ∂P) =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, ∫⁻ z, H ((t,ω),z) ∂(X.ν.restrict (Iio (0 : ℝ)))
        ∂positiveTimeLebesgue ∂P  := by sorry
