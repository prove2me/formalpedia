-- Prove2me | Theorems.hex_d0.hex_e1.Thm_Renaud2019_Parisian_generator_harmonicV2
-- name    : Renaud2019.Parisian.generator_harmonicV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:57:40.176693+00:00
-- url     : https://prove2.me/theorems/d0e1951b-76f4-5588-b5b8-7777d807a125
-- title:
--   Parisian harmonicity and candidate gradient, corrected zero interface
-- statement:
--   The candidate satisfies the killed generator equation at negative and in-barrier positive reserves, has gradient at least one, is regular and nonnegative. At zero its generator is nonpositive except in the pure-jump unbounded-variation case, where the pointwise inequality is neither claimed nor needed for the time integral.
-- source:
--   Renaud (2019), Section 4, corrected interface at zero; https://doi.org/10.3390/risks7030073

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem generator_harmonicV2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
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
    ((0 < L.σ ∨ L.BoundedVariation) → killedGenerator L p q f 0 ≤ 0) := by
  sorry

end Renaud2019.Parisian
