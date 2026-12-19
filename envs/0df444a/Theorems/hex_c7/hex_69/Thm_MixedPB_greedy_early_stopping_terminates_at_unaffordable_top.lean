-- Prove2me | Theorems.hex_c7.hex_69.Thm_MixedPB_greedy_early_stopping_terminates_at_unaffordable_top
-- name    : MixedPB.greedy_early_stopping_terminates_at_unaffordable_top
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:37:47.225719+00:00
-- url     : https://prove2.me/theorems/c769c80a-d42c-5df3-9cd5-f5329617b962
-- title:
--   Greedy with early stopping halts when the top project is unaffordable
-- statement:
--   This makes precise the defining property of **Greedy with early stopping** (Section 3.2): the rule "terminates as soon as the most supported unselected project is not affordable".
--
--   Let $I$ be a participatory budgeting instance with project costs $c$, let $B_{\mathrm G}$ be the budget available to Greedy, and let $P_0$ be the set of projects that are already selected. Suppose that every unselected project $p\notin P_0$ of maximum support among the unselected projects is unaffordable, that is,
--
--   $$
--   c(P_0)+c(p)>B_{\mathrm G}.
--   $$
--
--   Then:
--
--   1. if at least one unselected project exists, $P_0$ itself is an outcome of $\mathrm{Greedy}$ with early stopping, $\mathrm{Greedy}_{\mathrm{ES}}(B_{\mathrm G},P_0)$;
--   2. every outcome of $\mathrm{Greedy}_{\mathrm{ES}}(B_{\mathrm G},P_0)$ equals $P_0$, whatever tie-breaking is used.
--
--   Unlike the standard Greedy rule, which would skip the unaffordable top project and keep buying cheaper, less supported projects, the early-stopping variant spends nothing in this situation and passes the whole remaining budget on to the next rule of the mixed rule.
--
--   **Formalization Note** Outcomes are the end points of the relation `GreedyRun`, which keeps arbitrary tie-breaking among maximum-support projects. When every project is already in $P_0$, the run stops through the exhaustiveness clause, so part 2 needs no existence hypothesis.
-- source:
--   Mixed Voting Rules for Participatory Budgeting, Section 3.2 (p. 6–7): definition of Greedy with early stopping, 'terminates as soon as the most supported unselected project is not affordable'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem greedy_early_stopping_terminates_at_unaffordable_top {n : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P] (I : Instance n P) (B_G : ℝ) (P₀ : Finset P)
    (htop : ∀ p, MaxSupportUnselected I P₀ p → B_G < costSet I P₀ + I.cost p) :
    ((∃ p, MaxSupportUnselected I P₀ p) → IsGreedyOutcome I .earlyStopping B_G P₀ P₀) ∧
    (∀ T, IsGreedyOutcome I .earlyStopping B_G P₀ T → T = P₀) := by sorry

end MixedPB
