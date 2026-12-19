-- Prove2me | Theorems.hex_ac.hex_26.Thm_MixedPB_value_greedy_represents_all_if_consensus_project_has_best_ratio
-- name    : MixedPB.value_greedy_represents_all_if_consensus_project_has_best_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:44:11.856709+00:00
-- url     : https://prove2.me/theorems/ac26653c-afae-5e90-af2b-4115bb853ccd
-- title:
--   Value-greedy represents everyone when a consensus project has the best satisfaction-to-cost ratio
-- statement:
--   Let $I=(N,P,c,B,(A_i)_{i\in N})$ be a participatory-budgeting instance with $n$ voters, costs $c(p)>0$, budget $B>0$, and nonempty supporter sets $N_p=\{i:p\in A_i\}$. Let $\mu:P\to\mathbb R_{>0}$ be a positive shared satisfaction function, and consider the **value-greedy** rule (Section 7.2 of the source), which repeatedly adds an affordable project of maximum value for money
--   $$v(p)=\frac{|N_p|\,\mu(p)}{c(p)} .$$
--
--   Suppose there is a project $y$ approved by every voter ($N_y=N$) with $c(y)\le B$ whose satisfaction-to-cost ratio is maximal:
--   $$\frac{\mu(q)}{c(q)}\le\frac{\mu(y)}{c(y)}\qquad\text{for all } q\in P .$$
--   Then every outcome $T$ of value-greedy with budget $B$ started from the empty set represents every voter: $A_i\cap T\neq\emptyset$ for all $i\in N$.
--
--   Two special cases are worth recording. For **cost utilities** $\mu=c$ the ratio condition always holds, so an affordable consensus project alone suffices (as for standard Greedy). For **approval utilities** $\mu\equiv1$ the condition says that $y$ is a cheapest project, matching the corresponding guarantee for Greedy-CC and sequential Phragmén.
--
--   **Formalization Note** Value-greedy is the run relation `ValueGreedyRun` of the platform definitions and `projectValue` is $v$; the statement holds for every run, i.e. every tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (Greedy for general satisfaction functions) and Definition 16 (fraction of represented voters).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem value_greedy_represents_all_if_consensus_project_has_best_ratio {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q)
    (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget)
    (hratio : ∀ q, μ q / I.cost q ≤ μ y / I.cost y)
    (T : Finset P) (hT : ValueGreedyRun I μ I.budget ∅ T) :
    ∀ i, (I.approvals i ∩ T).Nonempty := by sorry

end MixedPB
