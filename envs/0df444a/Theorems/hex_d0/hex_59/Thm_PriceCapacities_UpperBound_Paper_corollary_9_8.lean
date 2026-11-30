-- Prove2me | Theorems.hex_d0.hex_59.Thm_PriceCapacities_UpperBound_Paper_corollary_9_8
-- name    : PriceCapacities.UpperBound.Paper.corollary_9_8
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:37:24.166104+00:00
-- url     : https://prove2.me/theorems/d0591227-dca8-4c2e-8d2c-734a0f5ad71e
-- title:
--   Corollary 9.8 — Power costs in doubling or bounded-pseudodimension spaces
-- statement:
--   Fix an integer $z\ge2$. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in a metric space of doubling dimension or distance pseudodimension at most $q$ admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O_z\!\left(k(q+1)\varepsilon^{-z}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   M. Prabhu, C. Schwiegelshohn, S. Shyam, The Price of Capacities for Clustering Coresets, Corollary 9.8. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Unconditional.lean#L69

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound.Paper

theorem corollary_9_8 (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      (HasDoublingDim X q ∨ HasDistPseudoDim X q) → ∀ P : WSet X, IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ z) * plog (k * (q + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound.Paper
