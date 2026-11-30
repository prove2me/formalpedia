-- Prove2me | Theorems.hex_b0.hex_81.Thm_PriceCapacities_UpperBound_theorem_7_1
-- name    : PriceCapacities.UpperBound.theorem_7_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:03:37.580432+00:00
-- url     : https://prove2.me/theorems/b08164be-7fd7-5641-ae6c-516ae6aeb037
-- title:
--   Theorem 7.1 — Doubling-metric k-median assuming Dudley
-- statement:
--   Assume Dudley's inequality. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in a metric space of doubling dimension at most $q$ admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O\!\left(k(q+1)\varepsilon^{-2}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Theorem 7.1 (repository formulation). https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/MainTheorems.lean#L1443

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem theorem_7_1 (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDoublingDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound
