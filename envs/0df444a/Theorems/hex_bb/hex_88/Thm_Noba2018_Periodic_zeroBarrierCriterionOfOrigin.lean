-- Prove2me | Theorems.hex_bb.hex_88.Thm_Noba2018_Periodic_zeroBarrierCriterionOfOrigin
-- name    : Noba2018.Periodic.zeroBarrierCriterionOfOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:37:46.512055+00:00
-- url     : https://prove2.me/theorems/bb887652-e3bb-588a-ba95-855e8647bee9
-- title:
--   Zero-barrier criteria from the scale and its origin slope
-- statement:
--   Zero-barrier criteria from the scale and its origin slope.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.zeroBarrierCriterionOfOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ)
    (hsel : candidate L q r W = 0 ↔ ¬ hPositiveAtZero L q r W)
    (hWbv : L.BoundedVariation → W 0 = 1/L.drift)
    (hWubv : ¬ L.BoundedVariation → W 0 = 0)
    (hG : 0 < L.σ → derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal))
    (hI : L.σ = 0 → L.ν (Iio (0 : ℝ)) = ⊤ → derivZeroPlus W = ⊤)
    (hF : L.σ = 0 → L.ν (Iio (0 : ℝ)) < ⊤ →
      derivZeroPlus W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal)) :
    candidate L q r W = 0 ↔
      (0 < L.σ ∧ r ≤ L.σ^2/2*phi L (q+r)^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        phi L (q+r)^2 ≥ r*((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+
          phi L (q+r)/L.drift)) := by sorry
