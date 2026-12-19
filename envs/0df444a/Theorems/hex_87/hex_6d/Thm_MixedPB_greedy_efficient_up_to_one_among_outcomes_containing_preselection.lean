-- Prove2me | Theorems.hex_87.hex_6d.Thm_MixedPB_greedy_efficient_up_to_one_among_outcomes_containing_preselection
-- name    : MixedPB.greedy_efficient_up_to_one_among_outcomes_containing_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:19:59.180577+00:00
-- url     : https://prove2.me/theorems/876ddfd4-8027-58a4-bf65-4ce06628c7ce
-- title:
--   Greedy(B_G, P0) is efficient up to one project among outcomes containing P0
-- statement:
--   Let $I$ be a participatory budgeting instance with cost satisfaction, so the utilitarian welfare of an outcome is $uw(S)=\sum_{p\in S}|N_p|\,c(p)$. Let $P_0$ be a pre-selected set and $B_{\mathrm G}$ a Greedy budget. Let $Q$ be any outcome of $\mathrm{Greedy}(B_{\mathrm G},P_0)$, in either the standard or the early-stopping variant and under any tie-breaking.
--
--   Then $Q$ is **efficient up to one project among the outcomes that contain $P_0$**. At least one of the following holds:
--
--   1. $uw(S)\le uw(Q)$ for every $S\supseteq P_0$ with $c(S)\le B_{\mathrm G}$;
--   2. there is a project $p\notin Q$ such that
--   $$
--   uw(S)\le uw(Q\cup\{p\})\qquad\text{for every } S\supseteq P_0 \text{ with } c(S)\le B_{\mathrm G}.
--   $$
--
--   Section 2 of the paper describes $\mathrm{Greedy}(B_{\mathrm G},P_0)$ as "greedily maximizing welfare (given that $P_0$ must be included in its outcome)". This theorem makes that sentence precise, in the sense of the knapsack-greedy guarantee. It complements Proposition 2, which compares Greedy's outcome with arbitrary sets of cost at most the available budget $B_{\mathrm G}-c(P_0)$. Here, instead, the comparison is with every budget-feasible outcome that retains the pre-selected projects.
--
--   **Formalization Note** Outcomes are the run relation `IsGreedyOutcome I v B_G P₀ Q` for either variant `v`; feasibility is `FeasibleAt I B_G S`, i.e. $c(S)\le B_{\mathrm G}$. No assumption on $c(P_0)$ is needed: if $c(P_0)>B_{\mathrm G}$ there is no feasible $S\supseteq P_0$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy rule paragraph: Greedy(B_G,P0) 'greedily maximizing welfare (given that P0 must be included in its outcome)'; efficiency up to one project; knapsack analogy); cf. Proposition 2.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem greedy_efficient_up_to_one_among_outcomes_containing_preselection {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (P₀ Q : Finset P)
    (hQ : IsGreedyOutcome I v B_G P₀ Q) :
    (∀ S, P₀ ⊆ S → FeasibleAt I B_G S → welfare I S ≤ welfare I Q) ∨
      ∃ p, p ∉ Q ∧ ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
        welfare I S ≤ welfare I (insert p Q) := by sorry

end MixedPB
