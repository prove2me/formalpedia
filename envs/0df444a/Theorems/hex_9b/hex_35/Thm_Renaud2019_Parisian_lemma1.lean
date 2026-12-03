-- Prove2me | Theorems.hex_9b.hex_35.Thm_Renaud2019_Parisian_lemma1
-- name    : Renaud2019.Parisian.lemma1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T20:02:51.866177+00:00
-- url     : https://prove2.me/theorems/9b3518e2-9fea-5b31-9ea1-a48f638d8401
-- title:
--   Lemma 1: stochastic verification under exponential Parisian killing
-- statement:
--   An admissible policy family attaining a finite nonnegative smooth candidate is optimal if the generator after ordinary discounting and Parisian killing is everywhere nonpositive, and its derivative on positive reserves is at least one. The corrected boundary regularity ensures the change-of-variable formula does not introduce an uncontrolled interface term.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Lemma 1, Equation (12); interface regularity correction.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem lemma1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (f : ℝ → ℝ) (D : ℝ → ℝ≥0 → Ω → ℝ)
    (hD : RealisesValue L p q f D)
    (hreg : VerificationRegular L f)
    (hgen : ∀ x : ℝ, killedGenerator L p q f x ≤ 0)
    (hgrad : ∀ x > 0, 1 ≤ deriv f x) :
    ∀ x : ℝ, clockPolicyValue L p q x (D x) = optimalValue L p q x := by
  sorry

end Renaud2019.Parisian
