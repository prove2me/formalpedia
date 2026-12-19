-- Prove2me | Theorems.hex_bc.hex_f0.Thm_MixedPB_unit_cost_greedy_optimal_among_outcomes_containing_preselection
-- name    : MixedPB.unit_cost_greedy_optimal_among_outcomes_containing_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:31:16.921802+00:00
-- url     : https://prove2.me/theorems/bcf000ab-2111-5c6d-83d7-cc832857dd9e
-- title:
--   Unit costs: Greedy(B_G, P0) is welfare-optimal among outcomes containing P0
-- statement:
--   Let $I$ be a participatory budgeting instance in which **every project has unit cost**, $c(p)=1$, as in approval-based multiwinner voting (Section 7.1). With cost satisfaction the welfare of an outcome is $uw(S)=\sum_{p\in S}|N_p|$. Let $P_0$ be a pre-selected set, let $B_{\mathrm G}$ be any real budget, and let $Q$ be any outcome of $\mathrm{Greedy}(B_{\mathrm G},P_0)$, in the standard or early-stopping variant and under any tie-breaking. Then
--   $$
--   uw(S)\le uw(Q)\qquad\text{for every } S\supseteq P_0 \text{ with } |S|\le B_{\mathrm G}.
--   $$
--   That is, with unit costs Greedy is **exactly welfare-optimal among all budget-feasible outcomes that keep the pre-selected projects**.
--
--   This extends the multiwinner efficiency of Greedy, which covers the case without pre-selection, to the mixed-rule setting: whatever projects an earlier rule pre-selected, a Greedy stage with unit costs completes them optimally. The budget need not be an integer.
--
--   **Formalization Note** Unit costs are the hypothesis `∀ p, I.cost p = 1`; feasibility is `FeasibleAt I B_G S`, i.e. $c(S)=|S|\le B_{\mathrm G}$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting: unit costs) and Section 2 (Greedy(B_G,P0) greedily maximizes welfare given that P0 must be included).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem unit_cost_greedy_optimal_among_outcomes_containing_preselection {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hunit : ∀ p, I.cost p = 1) (v : GreedyVariant) (B_G : ℝ)
    (P₀ Q : Finset P) (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    ∀ S, P₀ ⊆ S → FeasibleAt I B_G S → welfare I S ≤ welfare I Q := by sorry

end MixedPB
