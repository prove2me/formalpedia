-- Prove2me | Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
-- name    : Renaud2019.Parisian.logconvex_derivatives
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:02:00.428845+00:00
-- url     : https://prove2.me/theorems/c1d6c3ce-68f7-5179-a687-4a4dc03df3e6
-- title:
--   Appendix B (A3)–(A4): log-convexity and eventual increase
-- statement:
--   When the nonnegative discount has a strictly positive largest Laplace root and the jump tail is log-convex, the scale derivative and the exponentially averaged derivative are log-convex. The averaged derivative is continuous and strictly convex on the nonnegative axis, diverges at infinity, and is strictly increasing beyond the last classical minimiser. The classical minimiser exists.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Appendix B, Equations (A3)–(A4).

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem logconvex_derivatives {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
    let g := parisianDeriv L p q W
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) ∧
    LoeffenRenaud2010.LogConvex g ∧ StrictConvexOn ℝ (Ici 0) g ∧ ContinuousOn g (Ici 0) ∧
    Tendsto g atTop atTop ∧
    IsGreatest (classicalMinimisers W) (classicalBarrier W) ∧
    StrictMonoOn g (Ioi (classicalBarrier W)) := by
  sorry

end Renaud2019.Parisian
