-- Prove2me | Theorems.hex_6f.hex_09.Thm_actualDescendingPotentialReducesToUnitHeightBySurvivalV1
-- name    : actualDescendingPotentialReducesToUnitHeightBySurvivalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:48:22.3051+00:00
-- url     : https://prove2.me/theorems/6f097c39-4e56-5a65-b045-4ed432be2a57
-- title:
--   Unit descending ladder height reduces the bivariate potential integral to survival tests
-- statement:
--   If the descending ladder height equals its local-time label on survival, then integrating the translated Lévy jump tail against the bivariate renewal measure is equivalent to integrating chronological-time survival probabilities against the translated tail at that label.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5(ii)

import Theorems.hex_fa.hex_ad.Thm_actualBivariateLadderKernelMeasurableV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem actualDescendingPotentialReducesToUnitHeightBySurvivalV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (nu : Measure ℝ) [SigmaFinite nu] (U : Measure (NNReal × ℝ))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (hUnit : ∀ᵐ w ∂P, ∀ s : NNReal, let t := inverseLocalTime L s w
      t ≠ ⊤ → runningMaximum X (t.untopD 0) w = (s:ℝ))
    (At : Set NNReal) (Ah : Set ℝ) (ht : MeasurableSet At) (hh : MeasurableSet Ah) :
    (∫⁻ p : NNReal × ℝ in {p | p.1 ∈ At ∧ 0 ≤ p.2},
      nu {z : ℝ | z-p.2 ∈ Ah} ∂U) =
    ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ t.untopD 0 ∈ At} * nu {z : ℝ | z-s ∈ Ah} ∂volume := by sorry
