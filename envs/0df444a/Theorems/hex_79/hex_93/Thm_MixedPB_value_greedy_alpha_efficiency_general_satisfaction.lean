-- Prove2me | Theorems.hex_79.hex_93.Thm_MixedPB_value_greedy_alpha_efficiency_general_satisfaction
-- name    : MixedPB.value_greedy_alpha_efficiency_general_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:37:20.615273+00:00
-- url     : https://prove2.me/theorems/7993bc83-0158-5b8a-8ce4-c4be3c7e80b2
-- title:
--   Proposition 2 for general satisfaction (value-for-money Greedy)
-- statement:
--   Proposition 2 for general satisfaction functions: value-for-money Greedy with available budget share $\alpha$ is $\alpha$-efficient up to one project, with respect to the welfare induced by the satisfaction function.
--
--   Let $I$ be a participatory budgeting instance with budget $B$, and let $\mu$ be a nonnegative satisfaction function in which every supporter of $p$ derives satisfaction $\mu(p)$. The $\mu$-welfare of a set $S$ is
--   $$
--   W_\mu(S) = \sum_{i \in N} \mu_i(S), \qquad \mu_i(S) = \sum_{p \in S \cap A_i} \mu(p).
--   $$
--   Let value-for-money Greedy (Section 7.2) run from $P_0$ with rule budget $B_G$, and let $\alpha = (B_G - c(P_0))/B$ be its available budget share. Then every outcome $P^*$ is $\alpha$-efficient up to one project for $W_\mu$: either
--   $$
--   W_\mu(Q) \le W_\mu(P^*) \quad \text{for all } Q \text{ with } c(Q) \le \alpha B,
--   $$
--   or there is an unselected project $p \notin P^*$ with $W_\mu(Q) \le W_\mu(P^* \cup \{p\})$ for all $Q$ with $c(Q) \le \alpha B$.
--
--   For cost satisfaction ($\mu = c$) this is Proposition 2 of the paper for standard Greedy. Section 7.2 extends Greedy to general satisfaction functions by ranking projects by value for money $v(p) = |N_p|\mu(p)/c(p)$. The fractional-knapsack argument behind Proposition 2 carries over because $W_\mu(S) = \sum_{p \in S} c(p)\, v(p)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 2 (PDF p. 6) generalized to Section 7.2 'General Satisfaction Functions' (Greedy by value for money)

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB

theorem value_greedy_alpha_efficiency_general_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (B_G α : ℝ) (P₀ Pstar : Finset P)
    (hshare : AvailableShare I B_G P₀ α)
    (h : IsValueGreedyOutcome I μ B_G P₀ Pstar) :
    (∀ Q, FeasibleAt I (α * I.budget) Q →
        ∑ i, voterSatisfaction I μ i Q ≤ ∑ i, voterSatisfaction I μ i Pstar) ∨
      ∃ p ∉ Pstar, ∀ Q, FeasibleAt I (α * I.budget) Q →
        ∑ i, voterSatisfaction I μ i Q ≤ ∑ i, voterSatisfaction I μ i (insert p Pstar) := by sorry

end MixedPB
