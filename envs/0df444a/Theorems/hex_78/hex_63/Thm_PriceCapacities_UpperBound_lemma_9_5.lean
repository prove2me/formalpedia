-- Prove2me | Theorems.hex_78.hex_63.Thm_PriceCapacities_UpperBound_lemma_9_5
-- name    : PriceCapacities.UpperBound.lemma_9_5
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:04:25.79674+00:00
-- url     : https://prove2.me/theorems/78637268-09aa-4683-b084-1523dee21412
-- title:
--   Lemma 9.5 — Dimension-dependent Euclidean power costs assuming Dudley
-- statement:
--   Assume Dudley's inequality. Fix an integer $z\ge2$. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in $d$-dimensional Euclidean space admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O_z\!\left(k(d+1)\varepsilon^{-z}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   Prabhu, Schwiegelshohn and Shyam, The Price of Capacities for Clustering Coresets, Lemma 9.5 (repository formulation). https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/8b06a8828641f2f764dd8476ae5be2dea3b0a3be/CapacitatedCoresetsUpperBounds/Section9.lean#L569

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound

theorem lemma_9_5 (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (d + 1) * ε⁻¹ ^ z) * plog (k * (d + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound
