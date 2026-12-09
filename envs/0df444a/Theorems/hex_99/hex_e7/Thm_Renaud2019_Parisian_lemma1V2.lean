-- Prove2me | Theorems.hex_99.hex_e7.Thm_Renaud2019_Parisian_lemma1V2
-- name    : Renaud2019.Parisian.lemma1V2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:57:47.241419+00:00
-- url     : https://prove2.me/theorems/99e732ae-1f9f-5a4b-99c9-1061f43b3941
-- title:
--   Stochastic verification under exponential Parisian killing, corrected zero interface
-- statement:
--   An attainable nonnegative regular candidate with derivative at least one on positive reserves and nonpositive killed generator everywhere except, if the Gaussian coefficient vanishes and variation is unbounded, possibly at exactly zero, bounds and attains the optimal dividend value.
-- source:
--   Renaud (2019), Section 4, corrected interface at zero; https://doi.org/10.3390/risks7030073

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem lemma1V2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hD : RealisesValue L p q f D)
    (hreg : VerificationRegular L f)
    (hgen : ∀ x : ℝ, (x ≠ 0 ∨ 0 < L.σ ∨ L.BoundedVariation) →
      killedGenerator L p q f x ≤ 0)
    (hgrad : ∀ x > 0, 1 ≤ deriv f x) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by
  sorry

end Renaud2019.Parisian
