-- Prove2me | Theorems.hex_b6.hex_86.Thm_InterdepComplexity_lp_4_5
-- name    : InterdepComplexity.lp_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:25:27.773174+00:00
-- url     : https://prove2.me/theorems/b6864fa3-a2e0-53e8-b9d0-63ff7df9e217
-- title:
--   LP (4) / ILP (5): $1/R^*_V$ and $1/R^*_D$ are the optimal values for two agents
-- statement:
--   The LP (4) and ILP (5) formulations of the optimal ratios for two agents, from the proof of Lemma 4.15.
--
--   For $n=2$ an allocation is described by $x_1$ alone, since $x_2=1-x_1$. Consider the linear program
--
--   $$
--   \begin{aligned}
--   \text{maximize}\quad & \beta\\
--   \text{subject to}\quad & 0\le x_1(s)\le 1 && \forall s, &&(4a)\\
--   & x_1(s)\rho_1(s)+(1-x_1(s))\rho_2(s)\ge\beta && \forall s, &&(4b)\\
--   & x_1(s)\le x_1(s') && \forall s\prec s', &&(4c)
--   \end{aligned}
--   $$
--
--   and the integer program obtained by adding $x_1(s)\in\{0,1\}$ for all $s$ (5). Let $\rho$ be any collection of performance ratios, so that every $\rho_i(s)\in(0,1]$ and some $\rho_i(s)=1$ at each profile. Let $\sigma$ be any signal orders and $k\ge1$. Then:
--
--   1. the optimal value of LP (4) is attained and equals $1/R^*_V(\rho,\sigma)$;
--   2. the optimal value of ILP (5) is attained and equals $1/R^*_D(\rho,\sigma)$.
--
--   So the optimal randomized ratio is the inverse of the optimal value of LP (4), as stated in the paper, and the deterministic ratio is the inverse of the optimum of the ILP.
--
--   **Formalization Note.** Each claim is stated as `IsGreatest` of the set of feasible objective values $\beta$. `optV` and `optD` are the infima of $R_V$ over $T(\sigma)$ and of $R$ over $TD(\sigma)$.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Lemma 4.15, LP (4a)-(4c) and ILP (5), p. 23 (PDF 24)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

theorem lp_4_5 {k : ℕ} (hk : 0 < k) (ρ : Fin 2 → Profile 2 k → ℝ)
    (hρ : IsRatioCollection ρ) (σ : SignalOrders 2 k) :
    IsGreatest {β : ℝ | ∃ x₁ : Profile 2 k → ℝ, (∀ s, 0 ≤ x₁ s ∧ x₁ s ≤ 1) ∧
        (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) ∧
        (∀ a b, Prec σ a b → x₁ a ≤ x₁ b)} (1 / optV ρ σ) ∧
    IsGreatest {β : ℝ | ∃ x₁ : Profile 2 k → ℝ, (∀ s, x₁ s = 0 ∨ x₁ s = 1) ∧
        (∀ s, x₁ s * ρ 0 s + (1 - x₁ s) * ρ 1 s ≥ β) ∧
        (∀ a b, Prec σ a b → x₁ a ≤ x₁ b)} (1 / optD ρ σ) := by sorry

end InterdepComplexity
