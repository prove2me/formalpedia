-- Prove2me | Theorems.hex_c3.hex_51.Thm_PriceCapacities_UpperBound_Paper_lemma_9_5
-- name    : PriceCapacities.UpperBound.Paper.lemma_9_5
-- status  : Proved
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:37:40.444593+00:00
-- url     : https://prove2.me/theorems/c35103c6-4785-4f21-9bb4-84f682c9d953
-- title:
--   Lemma 9.5 — Dimension-dependent Euclidean power costs
-- statement:
--   Fix an integer $z\ge2$. For $k\ge1$ and $0<\varepsilon<1/2$, every finite nonnegative weighted input in $d$-dimensional Euclidean space admits a capacitated $\varepsilon$-coreset supported on the input with size $$\widetilde O_z\!\left(k(d+1)\varepsilon^{-z}\right).$$ The coreset preserves total mass and approximates every optimal assignment cost for specified centers and feasible loads. The bound suppresses logarithmic factors.
-- source:
--   M. Prabhu, C. Schwiegelshohn, S. Shyam, The Price of Capacities for Clustering Coresets, Lemma 9.5. https://github.com/sudarshanshy/capacitated-coresets-upper-bounds/blob/1308e6ff34ce68bed31fb12f40828344a314a5c5/CapacitatedCoresetsUpperBounds/Unconditional.lean#L60

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
open CapCoreset

namespace PriceCapacities.UpperBound.Paper

theorem lemma_9_5 (z : ℕ) (hz : 2 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (d + 1) * ε⁻¹ ^ z) * plog (k * (d + 1) / ε) ^ C := by sorry

end PriceCapacities.UpperBound.Paper
