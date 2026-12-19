-- Prove2me | Theorems.hex_4f.hex_ae.Thm_MixedPB_greedy_leaves_voter_unrepresented_greedy_cc_covers_all
-- name    : MixedPB.greedy_leaves_voter_unrepresented_greedy_cc_covers_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:09:19.144147+00:00
-- url     : https://prove2.me/theorems/4faec5a0-8d05-5944-abc9-b668048ea30b
-- title:
--   Greedy leaves a voter unrepresented where Greedy-CC covers all
-- statement:
--   Greedy and Greedy Chamberlin–Courant (Greedy-CC, Appendix E) can produce outcomes with opposite representation properties on the same instance. Every Greedy outcome leaves some voter unrepresented, while every Greedy-CC outcome represents every voter.
--
--   Consider $n=3$ voters, budget $B=2$, and three unit-cost projects $a,b,c$. Voters $1$ and $2$ both approve $a$ and $b$, and voter $3$ approves only $c$. Then, under every tie-breaking:
--   1. Greedy, which repeatedly adds an affordable project of maximum support, has an outcome, and every Greedy outcome is $\{a,b\}$ or a subset of it. Hence voter $3$ approves no selected project.
--   2. Greedy-CC, which repeatedly adds an affordable project covering the most currently unrepresented voters per unit of cost, has an outcome, and in every Greedy-CC outcome each voter approves at least one selected project.
--
--   Greedy spends the second unit of budget on a duplicate project for an already represented group. Greedy-CC instead uses it for the unrepresented voter, which is the motivation for including Greedy-CC among the rules mixed in Section 6.4.
--
--   **Formalization Note** The runs are `GreedyRun I I.budget .standard ∅` and `GreedyCCRun I I.budget ∅` (arbitrary tie-breaking), and "represented" means `(I.approvals i ∩ T).Nonempty`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Appendix E (Greedy Chamberlin-Courant) and Section 6.4 (Mixing Other Rules).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_leaves_voter_unrepresented_greedy_cc_covers_all :
    ∃ (I : Instance 3 (Fin 3)),
      (∃ T, GreedyRun I I.budget .standard ∅ T) ∧
      (∀ T, GreedyRun I I.budget .standard ∅ T → ∃ i, I.approvals i ∩ T = ∅) ∧
      (∃ T, GreedyCCRun I I.budget ∅ T) ∧
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) := by sorry

end MixedPB
