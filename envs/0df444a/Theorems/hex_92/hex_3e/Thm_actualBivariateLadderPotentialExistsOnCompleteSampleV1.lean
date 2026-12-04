-- Prove2me | Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
-- name    : actualBivariateLadderPotentialExistsOnCompleteSampleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:34:32.796241+00:00
-- url     : https://prove2.me/theorems/923eb29f-a4f6-5e16-8ee6-753ba07be414
-- title:
--   The actual bivariate ladder potential exists on the complete sample space
-- statement:
--   Bind the measurable surviving inverse-clock and ladder-height probability kernel over nonnegative local time and cast its chronological coordinate back to NNReal. The resulting measure realizes precisely the original clock formula on every Borel set; this supplies the potentials for the exact 7.7 marginal.

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem actualBivariateLadderPotentialExistsOnCompleteSampleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLm : ∀ t, Measurable (L t))
    (hMono : ∀ᵐ w ∂P, Monotone (fun r => L r w)) :
    ∃ U : Measure (NNReal × ℝ), ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume  := by sorry
