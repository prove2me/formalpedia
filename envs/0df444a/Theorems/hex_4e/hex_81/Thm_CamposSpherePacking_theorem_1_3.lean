-- Prove2me | Theorems.hex_4e.hex_81.Thm_CamposSpherePacking_theorem_1_3
-- name    : CamposSpherePacking.theorem_1_3
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T11:56:44.58639+00:00
-- url     : https://prove2.me/theorems/4e81eda3-a1b7-5648-8059-02f0889f3939
-- title:
--   Theorem 1.3: independent sets from a codegree bound
-- statement:
--   For every $\varepsilon>0$, there is a real threshold $\Delta_0>1$ such that for every real $\Delta\ge\Delta_0$ and every finite simple graph whose maximum degree is at most $\Delta$ and whose distinct vertex pairs have at most $\Delta/(128(\log\Delta)^7)$ common neighbors, the graph has an independent vertex set of size at least $(1-\varepsilon)|V|\log(\Delta)/\Delta$.
-- source:
--   Campos, Jenssen, Michelen, and Sahasrabudhe, “A new lower bound for sphere packing,” arXiv:2312.10026, Theorem 1.3, https://arxiv.org/abs/2312.10026

import Mathlib

namespace CamposSpherePacking
theorem theorem_1_3 (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℝ, 1 < Δ₀ ∧
      ∀ Δ : ℝ, Δ₀ ≤ Δ →
        ∀ {V : Type} [Fintype V] [DecidableEq V]
          (G : SimpleGraph V) [DecidableRel G.Adj],
          (∀ v : V, (G.degree v : ℝ) ≤ Δ) →
          (∀ u v : V, u ≠ v →
            ((G.commonNeighbors u v).ncard : ℝ) ≤
              (1 / 128 : ℝ) * Δ / (Real.log Δ) ^ 7) →
          ∃ I : Finset V,
            (∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v) ∧
            (1 - ε) * (Fintype.card V : ℝ) * Real.log Δ / Δ ≤
              (I.card : ℝ) := by
  sorry
end CamposSpherePacking
