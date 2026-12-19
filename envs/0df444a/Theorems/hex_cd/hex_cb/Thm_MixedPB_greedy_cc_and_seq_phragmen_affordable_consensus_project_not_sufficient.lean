-- Prove2me | Theorems.hex_cd.hex_cb.Thm_MixedPB_greedy_cc_and_seq_phragmen_affordable_consensus_project_not_sufficient
-- name    : MixedPB.greedy_cc_and_seq_phragmen_affordable_consensus_project_not_sufficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:43:00.146294+00:00
-- url     : https://prove2.me/theorems/cdcbe9e1-be92-5aac-b6dd-1c425f3e5dd2
-- title:
--   An affordable consensus project does not make Greedy-CC or sequential Phragmén represent everyone
-- statement:
--   For **Greedy Chamberlin–Courant** (Greedy-CC) and the adapted **sequential Phragmén** rule, the existence of an affordable project approved by every voter does *not* guarantee that every voter is represented.
--
--   Precisely: there is a participatory-budgeting instance $I$ with $n=2$ voters and a project $y$ such that
--
--   1. $y$ is approved by every voter, $N_y=N$, and $c(y)\le B$;
--   2. some outcome $T$ of Greedy-CC with budget $B$, started from the empty set, leaves some voter $i$ unrepresented, $A_i\cap T=\emptyset$;
--   3. some outcome $T'$ of sequential Phragmén with budget $B$, started from the empty set with zero loads, leaves some voter $i$ unrepresented, $A_i\cap T'=\emptyset$.
--
--   This contrasts with Greedy, MES and BOS, for which an affordable consensus project forces full representation, and it shows that the cost assumption in the companion result for Greedy-CC and Phragmén (the consensus project being a cheapest project) cannot simply be dropped.
--
--   **Formalization Note** The instance used has two projects: $x$ with cost $9/10$ approved only by voter $1$ (index $0$), and $y$ with cost $2$ approved by both voters, with budget $B=2$. The runs are the relational run predicates `GreedyCCRun` and `SeqPhragmenRun` of the platform definitions.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy-CC, adapted Sequential Phragmén) and Definition 16 (fraction of represented voters).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_and_seq_phragmen_affordable_consensus_project_not_sufficient :
    ∃ (I : Instance 2 (Fin 2)) (y : Fin 2),
      supporters I y = Finset.univ ∧ I.cost y ≤ I.budget ∧
      (∃ T, GreedyCCRun I I.budget ∅ T ∧ ∃ i, I.approvals i ∩ T = ∅) ∧
      (∃ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T ∧ ∃ i, I.approvals i ∩ T = ∅) := by sorry

end MixedPB
