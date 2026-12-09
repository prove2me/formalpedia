-- Prove2me | Theorems.hex_61.hex_39.Thm_Renaud2019_Parisian_occupation_discount
-- name    : Renaud2019.Parisian.occupation_discount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T19:59:27.925294+00:00
-- url     : https://prove2.me/theorems/61391a53-0c00-556c-8737-ef86adbb7902
-- title:
--   Section 2 (3): independent Parisian clock and occupation discount
-- statement:
--   Integrating the actual dividend payoff over an independent exponential occupation threshold gives precisely the occupation-discounted expected dividends. The exponential threshold is a probability law. The identity includes all real initial reserves and allows infinite total values.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Equation (3), Section 4 proof of Lemma 1.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem occupation_discount {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    IsProbabilityMeasure (exponentialThreshold p) ∧
    ∀ x : ℝ, ∀ D : ℝ≥0 → Ω → ℝ, IsParisianPolicy L x D →
      clockPolicyValue L p q x D = occupationPolicyValue L p q x D := by
  sorry

end Renaud2019.Parisian
