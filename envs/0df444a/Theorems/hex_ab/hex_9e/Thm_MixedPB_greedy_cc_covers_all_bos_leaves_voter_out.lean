-- Prove2me | Theorems.hex_ab.hex_9e.Thm_MixedPB_greedy_cc_covers_all_bos_leaves_voter_out
-- name    : MixedPB.greedy_cc_covers_all_bos_leaves_voter_out
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:53:50.366339+00:00
-- url     : https://prove2.me/theorems/ab9eacdd-0c2b-5d03-a1b6-916b909b84b1
-- title:
--   Greedy-CC can represent every voter where BOS leaves a voter out
-- statement:
--   Greedy Chamberlin–Courant can achieve full representation on an instance where BOS (the Method of Equal Shares with Bounded Overspending) does not.
--
--   Precisely, there is a participatory-budgeting instance $I$ with $n=3$ voters such that
--
--   1. every outcome $T$ of **Greedy-CC** with budget $B$, started from the empty set, represents every voter: $A_i\cap T\neq\emptyset$ for all $i$;
--   2. some run of **BOS** with budget $B$, started from the empty set with equal voter budgets $B/n$, ends with an outcome $Q$ that leaves a voter unrepresented: $A_i\cap Q=\emptyset$ for some $i$.
--
--   The instance has projects $p_0,p_1$ of cost $1$, both approved by voters $1$ and $2$, and a project $p_2$ of cost $11/10$ approved only by voter $3$; the budget is $B=21/10$. Although BOS may overspend (fund a project with only a fraction $\alpha$ of its cost covered by supporters), the overspending ratio for $p_2$ is too large, and BOS spends the budget on $p_0$ and $p_1$.
--
--   Together with the analogous separation for MES, this shows that both equal-shares-type rules can fall short of Greedy-CC in the fraction of represented voters (Definition 16 of the source).
--
--   **Formalization Note** BOS is the run relation `BOSRun` (Appendix E), and Greedy-CC is `GreedyCCRun`. Item 2 is existential because BOS may break the tie between $p_0$ and $p_1$ in either order.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending; Greedy Chamberlin-Courant) and Definition 16 (fraction of represented voters).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_covers_all_bos_leaves_voter_out :
    ∃ I : Instance 3 (Fin 3),
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
      ∃ bf Q, BOSRun I I.budget (fun _ => I.budget / 3) ∅ bf Q ∧
        ∃ i, I.approvals i ∩ Q = ∅ := by sorry

end MixedPB
