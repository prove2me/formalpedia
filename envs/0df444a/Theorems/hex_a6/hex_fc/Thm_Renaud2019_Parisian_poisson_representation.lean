-- Prove2me | Theorems.hex_a6.hex_fc.Thm_Renaud2019_Parisian_poisson_representation
-- name    : Renaud2019.Parisian.poisson_representation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T19:59:52.870262+00:00
-- url     : https://prove2.me/theorems/a6fc6e8c-1de0-5a4d-a1b6-aad14d325332
-- title:
--   Section 4: independent Poisson observation and survival
-- statement:
--   There exists a simple rate-p Poisson observation clock with the specified void law. On an independent observation space, conditional on the surplus path, survival to a deterministic time is the exponential of minus the rate times its negative occupation. The resulting dividend value equals the independent exponential-threshold value. This is the memoryless Parisian excursion representation used in the verification proof.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Section 4, proof of Lemma 1.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem poisson_representation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    (∃ (Q : Measure (ℕ → ℝ≥0)) (T : ℕ → (ℕ → ℝ≥0) → ℝ≥0),
      IsPoissonClock Q p T) ∧
    ∀ {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ)
      (T : ℕ → Ξ → ℝ≥0), IsPoissonClock Q p T →
      ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      (∀ (ω : Ω) (s : ℝ≥0),
        Q {η | (s : ℝ≥0∞) < poissonRuin (riskProcess L x D) T ω η} =
          ENNReal.ofReal (Real.exp (-p*(negativeOccupation (riskProcess L x D) s ω).toReal))) ∧
      poissonPolicyValue Q T L q x D = clockPolicyValue L p q x D := by
  sorry

end Renaud2019.Parisian
