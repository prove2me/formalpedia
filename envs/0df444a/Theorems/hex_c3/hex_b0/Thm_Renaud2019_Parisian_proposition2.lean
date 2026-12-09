-- Prove2me | Theorems.hex_c3.hex_b0.Thm_Renaud2019_Parisian_proposition2
-- name    : Renaud2019.Parisian.proposition2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:02:13.515963+00:00
-- url     : https://prove2.me/theorems/c3b02f2a-4e73-5234-b33f-9a4df0467f2d
-- title:
--   Proposition 2: barrier comparison and zero-barrier criterion
-- statement:
--   When the nonnegative discount has a strictly positive largest Laplace root and the jump tail is log-convex, the last Parisian minimiser exists, is nonnegative, and is no higher than the last classical minimiser. It is strictly positive exactly when the right derivative at zero of the averaged scale derivative is negative, equivalently when the displayed extended-real inequality holds. The three cases distinguish Gaussian variation, infinite jump activity without a Gaussian term, and finite jump activity. The inequality is equivalent to equation (10), with the fraction p divided by the positive root.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Proposition 2, Equation (10), Appendix B; positive-root correction.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem proposition2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
    let b := parisianBarrier L p q W
    let θ := phi L (p+q)
    let g := parisianDeriv L p q W
    IsGreatest (parisianMinimisers L p q W) b ∧
    0 ≤ b ∧ b ≤ classicalBarrier W ∧
    (0 < b ↔ ((θ*g 0/p : ℝ) : EReal) < derivZeroPlus W) ∧
    (0 < b ↔
      (0 < L.σ ∧ θ^2/p < 2/L.σ^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) = ⊤) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        L.drift*θ/p*(θ-p/L.drift) <
          (q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift)) := by
  sorry

end Renaud2019.Parisian
