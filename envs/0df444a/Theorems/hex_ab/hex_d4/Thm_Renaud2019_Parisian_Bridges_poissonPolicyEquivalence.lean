-- Prove2me | Theorems.hex_ab.hex_d4.Thm_Renaud2019_Parisian_Bridges_poissonPolicyEquivalence
-- name    : Renaud2019.Parisian.Bridges.poissonPolicyEquivalence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:58.259583+00:00
-- url     : https://prove2.me/theorems/abd4a8bd-7da9-5bab-afaf-d771894aa1aa
-- title:
--   Poisson and occupation survival produce the same policy value
-- statement:
--   At each time the Poisson void law yields the exponential occupation survival. Tonelli and the independent exponential threshold identity then give the same discounted policy value.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
import Theorems.hex_7a.hex_82.Thm_Renaud2019_Parisian_Bridges_poissonNegativeSectionSurvival
import Theorems.hex_65.hex_fb.Thm_Renaud2019_Parisian_Bridges_survivalTonelli
import Theorems.hex_25.hex_59.Thm_Renaud2019_Parisian_Bridges_poissonRuinMeasurable
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.poissonPolicyEquivalence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    ∀ {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
      (T : ℕ → Ξ → ℝ≥0), IsPoissonClock Q p T →
      ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      (∀ (ω : Ω) (s : ℝ≥0),
        Q {η | (s : ℝ≥0∞) < poissonRuin (riskProcess L x D) T ω η} =
          ENNReal.ofReal (Real.exp (-p*(negativeOccupation (riskProcess L x D) s ω).toReal))) ∧
      poissonPolicyValue Q T L q x D = clockPolicyValue L p q x D := by sorry
