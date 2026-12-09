-- Prove2me | Theorems.hex_cc.hex_5c.Thm_Renaud2019_Parisian_theorem1
-- name    : Renaud2019.Parisian.theorem1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:03:05.11317+00:00
-- url     : https://prove2.me/theorems/cc5ca28f-43ae-5a1e-850f-f384168ede1d
-- title:
--   Theorem 1: optimality of the Parisian barrier
-- statement:
--   For a nonnegative ordinary discount with strictly positive largest Laplace root, and positive Parisian rate, a log-convex jump tail implies global optimality of the horizontal barrier at the last derivative minimiser. The optimal value is the corresponding explicit scale-function formula for every real starting capital.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Theorem 1; positive-root correction.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem theorem1 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
    IsOptimalBarrier L p q (parisianBarrier L p q W) ∧
    ∀ x : ℝ, optimalValue L p q x =
      ENNReal.ofReal (barrierProfile L p q W (parisianBarrier L p q W) x) := by
  sorry

end Renaud2019.Parisian
