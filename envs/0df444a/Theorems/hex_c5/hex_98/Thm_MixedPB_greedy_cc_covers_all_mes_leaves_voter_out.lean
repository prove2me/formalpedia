-- Prove2me | Theorems.hex_c5.hex_98.Thm_MixedPB_greedy_cc_covers_all_mes_leaves_voter_out
-- name    : MixedPB.greedy_cc_covers_all_mes_leaves_voter_out
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:52:32.943893+00:00
-- url     : https://prove2.me/theorems/c598939e-fbff-5d28-90da-395144e2e1cf
-- title:
--   Greedy-CC can represent every voter where MES leaves a voter out
-- statement:
--   Greedy Chamberlin–Courant can achieve full representation on an instance where the Method of Equal Shares cannot.
--
--   Precisely, there is a participatory-budgeting instance $I$ with $n=3$ voters such that
--
--   1. every outcome $T$ of **Greedy-CC** with budget $B$, started from the empty set, represents every voter: $A_i\cap T\neq\emptyset$ for all $i$;
--   2. some outcome $Q$ of **MES** with cost satisfaction, started from the empty set with equal voter budgets $B/n$, leaves a voter unrepresented: $A_i\cap Q=\emptyset$ for some $i$.
--
--   The instance has projects $p_0,p_1$ of cost $1$, both approved by voters $1$ and $2$, and a project $p_2$ of cost $11/10$ approved only by voter $3$; the budget is $B=21/10$. Greedy-CC first buys $p_0$ or $p_1$ and then $p_2$, covering everyone; under MES, voter $3$ holds only $7/10<11/10$ and can never buy $p_2$.
--
--   This separates the two rules with respect to the fraction of represented voters (Definition 16 of the source): MES's proportional budgeting can leave a small group without any project even when a full cover is affordable.
--
--   **Formalization Note** Greedy-CC is `GreedyCCRun`; MES outcomes are `IsCostMESOutcome` (cost satisfaction $\mu=c$, any tie-breaking). Item 2 is existential since MES may break ties between $p_0$ and $p_1$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (MES), Appendix E (Greedy Chamberlin-Courant) and Definition 16 (fraction of represented voters).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_covers_all_mes_leaves_voter_out :
    ∃ I : Instance 3 (Fin 3),
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
      ∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / 3) Q ∧ ∃ i, I.approvals i ∩ Q = ∅ := by sorry

end MixedPB
