-- Prove2me | Theorems.hex_7d.hex_12.Thm_PriceCapacities_UpperBound_corollary_9_8
-- name    : PriceCapacities.UpperBound.corollary_9_8
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:03:48.187446+00:00
-- url     : https://prove2.me/theorems/7d12de9d-9b8b-548e-b2af-124245dacc14
-- title:
--   Corollary 9.8 — Power costs in doubling or bounded-pseudodimension spaces assuming Dudley
-- statement:
--   Assume Dudley's inequality. Fix an integer $z\ge2$. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in a metric space of doubling dimension or distance pseudodimension at most $q$ admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O_z\!\left(k(q+1)\varepsilon^{-z}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Corollary 9.8 (repository formulation). https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/Section9.lean#L603

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem corollary_9_8 (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      (HasDoublingDim X q ∨ HasDistPseudoDim X q) → ∀ P : WSet X, IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ z) * plog (k * (q + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound
