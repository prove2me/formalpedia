-- Prove2me | Theorems.hex_7b.hex_52.Thm_Renaud2019_Parisian_Bridges_zeroDiscountInfiniteBarrier
-- name    : Renaud2019.Parisian.Bridges.zeroDiscountInfiniteBarrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:51:31.328897+00:00
-- url     : https://prove2.me/theorems/7b52f338-04fe-5bad-b07c-1a288df31693
-- title:
--   Vanishing barrier derivative makes the undiscounted value unbounded
-- statement:
--   When the barrier values at zero are reciprocals of a strictly positive function tending to zero, each finite barrier has finite value but their supremum and the optimal value are infinite. No finite barrier attains the optimum.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.zeroDiscountInfiniteBarrier {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p : ℝ)
    (g : ℝ → ℝ) (hg : ∀ b ≥ 0, 0 < g b) (hlim : Tendsto g atTop (𝓝 0))
    (hval : ∀ b ≥ 0, IsParisianPolicy L 0 (barrierStrategy L 0 b) ∧
      actualBarrierValue L p 0 b 0 = ENNReal.ofReal (1 / g b)) :
    (∀ b ≥ 0, actualBarrierValue L p 0 b 0 < ⊤) ∧
    (⨆ (b : ℝ) (_ : 0 ≤ b), actualBarrierValue L p 0 b 0) = ⊤ ∧
    optimalValue L p 0 0 = ⊤ ∧
    ¬ ∃ b : ℝ, IsOptimalBarrier L p 0 b := by sorry
