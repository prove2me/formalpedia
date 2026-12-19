-- Prove2me | Theorems.hex_cb.hex_d9.Thm_MixedPB_value_greedy_efficient_up_to_one_among_outcomes_containing_preselection
-- name    : MixedPB.value_greedy_efficient_up_to_one_among_outcomes_containing_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:25:03.444583+00:00
-- url     : https://prove2.me/theorems/cbd9689c-22ea-5d30-81c9-0ac441c72a25
-- title:
--   Value-Greedy with pre-selection is efficient up to one project among outcomes containing P0
-- statement:
--   This is the general-satisfaction version (Section 7.2) of the statement that Greedy with pre-selection greedily maximizes welfare among the outcomes that keep the pre-selected projects.
--
--   Let $I$ be a participatory budgeting instance and let $\mu$ be an additive, shared satisfaction function with $\mu(p)\ge 0$ for every project $p$. The welfare of an outcome is $uw_\mu(S)=\sum_{i\in N}\mu_i(S)=\sum_{p\in S}|N_p|\,\mu(p)$. Let $P_0$ be a pre-selected set and $B_{\mathrm G}$ a budget, and let $Q$ be any outcome of Value-Greedy from $P_0$ at budget $B_{\mathrm G}$, under any tie-breaking. Value-Greedy repeatedly adds an affordable project of maximum value for money $v(p)=|N_p|\mu(p)/c(p)$.
--
--   Then at least one of the following holds:
--
--   1. $uw_\mu(S)\le uw_\mu(Q)$ for every $S\supseteq P_0$ with $c(S)\le B_{\mathrm G}$;
--   2. there is a project $p\notin Q$ such that
--   $$
--   uw_\mu(S)\le uw_\mu(Q\cup\{p\})\qquad\text{for every } S\supseteq P_0 \text{ with } c(S)\le B_{\mathrm G}.
--   $$
--
--   In words, Value-Greedy is efficient up to one project relative to all budget-feasible outcomes that contain $P_0$. The existing general-satisfaction efficiency result compares Value-Greedy's outcome only with arbitrary sets whose cost is at most the residual budget $B_{\mathrm G}-c(P_0)$; this statement compares it with every feasible outcome that retains the pre-selected projects.
--
--   **Formalization Note** Welfare is written as `∑ i, voterSatisfaction I μ i S`, and outcomes are the run relation `IsValueGreedyOutcome I μ B_G P₀ Q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (General Satisfaction Functions: Greedy by value for money) and Section 2 (Greedy(B_G,P0) greedily maximizes welfare given that P0 must be included; efficiency up to one project).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem value_greedy_efficient_up_to_one_among_outcomes_containing_preselection {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (B_G : ℝ) (P₀ Q : Finset P)
    (hQ : IsValueGreedyOutcome I μ B_G P₀ Q) :
    (∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
        ∑ i, voterSatisfaction I μ i S ≤ ∑ i, voterSatisfaction I μ i Q) ∨
      ∃ p, p ∉ Q ∧ ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
        ∑ i, voterSatisfaction I μ i S ≤ ∑ i, voterSatisfaction I μ i (insert p Q) := by sorry

end MixedPB
