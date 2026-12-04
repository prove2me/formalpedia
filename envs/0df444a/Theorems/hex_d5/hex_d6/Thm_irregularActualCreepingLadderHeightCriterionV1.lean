-- Prove2me | Theorems.hex_d5.hex_d6.Thm_irregularActualCreepingLadderHeightCriterionV1
-- name    : irregularActualCreepingLadderHeightCriterionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:57.310386+00:00
-- url     : https://prove2.me/theorems/d5d619c2-352e-5e20-ace3-e1bd9e8a1067
-- title:
--   The ladder-height creeping criterion in the irregular case
-- statement:
--   In the irregular case neither upward creeping nor strictly positive ascending height drift occurs.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Theorems.hex_22.hex_c2.Thm_irregularAdmissibleMaximumClocksCannotCreepV1
import Theorems.hex_85.hex_ad.Thm_irregularAdmissibleClockAscendingHeightSlopeZeroV1
open MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem irregularActualCreepingLadderHeightCriterionV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hI : IsIrregularFor P X 0 (Ici 0))
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    ∀ x : ℝ, 0 < x →
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x ↔
        ∃ d : ℝ, 0 < d ∧ Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 d)) := by sorry
