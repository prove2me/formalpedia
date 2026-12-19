-- Prove2me | Theorems.hex_c6.hex_36.Thm_MixedPB_greedy_cc_and_seq_phragmen_represent_all_if_cheapest_project_is_consensus
-- name    : MixedPB.greedy_cc_and_seq_phragmen_represent_all_if_cheapest_project_is_consensus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:41:42.058051+00:00
-- url     : https://prove2.me/theorems/c6368d41-ec86-52b1-887c-47a8e2262a20
-- title:
--   Greedy-CC and sequential Phragmén represent everyone when the cheapest project is a consensus project
-- statement:
--   Let $I=(N,P,c,B,(A_i)_{i\in N})$ be a participatory-budgeting instance with $n$ voters, project costs $c(p)>0$, budget $B>0$, approval sets $A_i\subseteq P$, and nonempty supporter sets $N_p=\{i : p\in A_i\}$. Suppose a project $y$ is approved by every voter ($N_y=N$), fits in the budget ($c(y)\le B$), and is a **cheapest** project:
--   $$c(y)\le c(q)\qquad\text{for all } q\in P .$$
--
--   Then both of the following hold.
--
--   1. Every outcome $T$ of **Greedy Chamberlin–Courant** (Greedy-CC) run with budget $B$ from the empty set represents every voter.
--   2. Every outcome $T$ of the adapted **sequential Phragmén** rule run with budget $B$ from the empty set and zero initial loads represents every voter.
--
--   That is, $A_i\cap T\neq\emptyset$ for all $i\in N$, so the fraction of represented voters (Definition 16 of the source) is $1$.
--
--   Both rules score projects per unit of cost, so — unlike for Greedy, MES and BOS — an affordable consensus project alone does not guarantee full representation (a cheap project with a single supporter can be chosen first and exhaust the budget). The cheapest-cost assumption is exactly what restores the guarantee.
--
--   **Formalization Note** Greedy-CC and sequential Phragmén are the run relations `GreedyCCRun` and `SeqPhragmenRun` of the platform definitions; the statement quantifies over all runs, hence over all tie-breakings.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy-CC, adapted Sequential Phragmén) and Definition 16 (fraction of represented voters).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_and_seq_phragmen_represent_all_if_cheapest_project_is_consensus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (y : P) (hy : supporters I y = Finset.univ) (hcost : I.cost y ≤ I.budget)
    (hcheap : ∀ q, I.cost y ≤ I.cost q) :
    (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
    (∀ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T →
      ∀ i, (I.approvals i ∩ T).Nonempty) := by sorry

end MixedPB
