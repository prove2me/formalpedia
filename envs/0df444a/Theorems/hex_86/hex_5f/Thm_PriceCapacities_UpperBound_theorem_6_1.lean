-- Prove2me | Theorems.hex_86.hex_5f.Thm_PriceCapacities_UpperBound_theorem_6_1
-- name    : PriceCapacities.UpperBound.theorem_6_1
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:03:49.005583+00:00
-- url     : https://prove2.me/theorems/865fb854-13b7-4ff0-b9df-245193e653eb
-- title:
--   Theorem 6.1 — Dimension-independent Euclidean k-median assuming Dudley and terminal embeddings
-- statement:
--   Assume Dudley's inequality and the Euclidean terminal embedding theorem. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in Euclidean space of arbitrary dimension admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O\!\left(k\varepsilon^{-2}\min\{\sqrt{k},\varepsilon^{-1}\}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Theorem 6.1 (repository formulation). https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/MainTheorems.lean#L1435

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem theorem_6_1 (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ 2 * min (Real.sqrt k) ε⁻¹) * plog (k / ε) ^ C := by sorry

end PriceCapacities.UpperBound
