-- Prove2me | Theorems.hex_7b.hex_d6.Thm_Renaud2019_Parisian_generator_harmonic
-- name    : Renaud2019.Parisian.generator_harmonic
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T20:02:25.980903+00:00
-- url     : https://prove2.me/theorems/7bd65f56-838a-58ed-992a-ad88fef9344e
-- title:
--   Section 4: Parisian harmonicity and candidate gradient
-- statement:
--   The candidate at the last Parisian minimiser has nonnegative value, the necessary smoothness and derivative at least one on positive reserves. Its killed generator vanishes below zero and on the positive continuation interval including a positive barrier, and is nonpositive at zero. The zero-interface inequality accounts for the zero-barrier Gaussian case, in which equality at zero is not required.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Section 4, Equation (13) and proof of Theorem 1.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem generator_harmonic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
    let b := parisianBarrier L p q W
    let f := barrierProfile L p q W b
    (∀ x : ℝ, x < 0 ∨ (0 < x ∧ x ≤ b) → killedGenerator L p q f x = 0) ∧
    (∀ x > 0, 1 ≤ deriv f x) ∧
    VerificationRegular L f ∧ (∀ x : ℝ, 0 ≤ f x) ∧
    killedGenerator L p q f 0 ≤ 0 := by
  sorry

end Renaud2019.Parisian
