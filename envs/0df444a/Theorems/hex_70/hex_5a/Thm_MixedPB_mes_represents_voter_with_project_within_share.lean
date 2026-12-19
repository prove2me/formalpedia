-- Prove2me | Theorems.hex_70.hex_5a.Thm_MixedPB_mes_represents_voter_with_project_within_share
-- name    : MixedPB.mes_represents_voter_with_project_within_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:59:24.19031+00:00
-- url     : https://prove2.me/theorems/705a6853-9184-5f37-a9ca-57754f2370fc
-- title:
--   MES represents every voter who approves a project costing at most B/n
-- statement:
--   Let $I$ be a participatory-budgeting instance with $n$ voters and budget $B$, and let $\mu$ be any common satisfaction function. Let $Q$ be any outcome of the **Method of Equal Shares** (MES) started from the empty set with equal voter budgets $B/n$.
--
--   If voter $i$ approves some project $q$ whose cost is at most one equal share of the budget, $c(q)\le B/n$, then $i$ is represented in $Q$:
--   $$A_i\cap Q\neq\emptyset .$$
--
--   The reason is that a voter only pays for projects they approve. A voter who ends up unrepresented has therefore spent nothing and still holds $B/n$, which alone would pay for $q$, so MES would not have stopped.
--
--   **Corollary (multiwinner setting).** With unit costs and $B\ge n$, every voter who approves at least one project is represented by every MES outcome. The fraction of represented voters (Definition 16) is then $1$, matching Greedy-CC and in contrast with standard Greedy.
--
--   **Formalization Note** MES outcomes are `IsMESOutcome I μ ∅ (fun _ => B/n) Q`, that is, a terminal state of some MES run, for every tie-breaking.
--
--   **Relation to EJR+.** For cost satisfaction $\mu=c$, this is the single-voter case ($N'=\{i\}$, $\alpha=1$) of [EJR+ up to any project for MES](p2m:theorem/ae004f2b-87ad-53f2-84dd-8b1bacb22e1e). The statement here holds for an arbitrary satisfaction function $\mu$, and its proof uses only the fact that unrepresented voters never pay.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares), Section 7.1 (multiwinner setting) and Definition 16 (fraction of represented voters).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_represents_voter_with_project_within_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (Q : Finset P)
    (hQ : IsMESOutcome I μ ∅ (fun _ => I.budget / n) Q)
    (i : Fin n) (q : P) (hq : q ∈ I.approvals i) (hc : I.cost q ≤ I.budget / n) :
    (I.approvals i ∩ Q).Nonempty := by sorry

end MixedPB
