-- Prove2me | Theorems.hex_68.hex_0c.Thm_MixedPB_greedy_and_bos_represent_all_if_consensus_project_affordable
-- name    : MixedPB.greedy_and_bos_represent_all_if_consensus_project_affordable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:40:24.835729+00:00
-- url     : https://prove2.me/theorems/680c7193-8fc9-5690-b68a-0bc560f809e7
-- title:
--   Greedy and BOS represent everyone when a consensus project fits
-- statement:
--   Let $I=(N,P,c,B,(A_i)_{i\in N})$ be a participatory-budgeting instance with $n$ voters, project costs $c(p)>0$, budget $B>0$, approval sets $A_i\subseteq P$, and supporter sets $N_p=\{i : p\in A_i\}$, each assumed nonempty. Suppose there is a **consensus project** $y$, approved by every voter ($N_y=N$), whose cost fits in the budget, $c(y)\le B$.
--
--   Then both of the following hold.
--
--   1. Every outcome $T$ of the standard (support-ordered) **Greedy** rule run with budget $B$ from the empty set represents every voter: $A_i\cap T\neq\emptyset$ for all $i\in N$.
--   2. Every outcome $T$ of **BOS** (the Method of Equal Shares with Bounded Overspending) run with budget $B$ from the empty set and equal initial voter budgets $B/n$ represents every voter, i.e.
--   $$\forall i\in N:\quad A_i\cap T\neq\emptyset .$$
--
--   In other words, when an affordable project is approved by everybody, the first project chosen by Greedy and by BOS is approved by everybody, so the fraction of represented voters (Definition 16 of the source) equals $1$. This complements the analogous guarantee for the Method of Equal Shares and sits in contrast with the worst-case representation bounds proved for sequential Phragmén and value-greedy rules.
--
--   **Formalization Note** The Greedy and BOS rules are the relational run predicates `GreedyRun` (variant `.standard`) and `BOSRun` from the platform definitions; the statement quantifies over all runs, so it holds for every tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy, BOS) and Definition 16 (fraction of represented voters).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_and_bos_represent_all_if_consensus_project_affordable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget) :
    (∀ T, GreedyRun I I.budget .standard ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
    (∀ bf T, BOSRun I I.budget (fun _ => I.budget / n) ∅ bf T →
      ∀ i, (I.approvals i ∩ T).Nonempty) := by sorry

end MixedPB
