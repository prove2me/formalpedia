-- Prove2me | Theorems.hex_5b.hex_0c.Thm_PriceCapacities_UpperBound_Paper_theorem_7_1
-- name    : PriceCapacities.UpperBound.Paper.theorem_7_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:37:31.375319+00:00
-- url     : https://prove2.me/theorems/5b0c713d-8adc-4587-a2f9-da68a0fe1aad
-- title:
--   Theorem 7.1 — Doubling-metric k-median
-- statement:
--   For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in a metric space of doubling dimension at most $q$ admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O\!\left(k(q+1)\varepsilon^{-2}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   M. Prabhu, C. Schwiegelshohn, S. Shyam, The Price of Capacities for Clustering Coresets, Theorem 7.1. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Unconditional.lean#L34

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound.Paper

theorem theorem_7_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDoublingDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound.Paper
