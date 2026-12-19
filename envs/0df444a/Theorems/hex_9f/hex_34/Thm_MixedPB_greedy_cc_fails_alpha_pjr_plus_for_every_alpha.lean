-- Prove2me | Theorems.hex_9f.hex_34.Thm_MixedPB_greedy_cc_fails_alpha_pjr_plus_for_every_alpha
-- name    : MixedPB.greedy_cc_fails_alpha_pjr_plus_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:44:39.988917+00:00
-- url     : https://prove2.me/theorems/9f349cf9-3b8d-5908-8cc0-b88fc1579b9d
-- title:
--   GreedyCC fails $\alpha$-PJR+ for every $\alpha>0$
-- statement:
--   Greedy Chamberlin–Courant does not satisfy PJR+ up to any project, even approximately.
--
--   For every $\alpha>0$ there is an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$) with the following properties:
--
--   1. GreedyCC with budget $B$, run from the empty set, has an outcome.
--   2. *Every* GreedyCC outcome $Q$ violates $\alpha$-PJR+: some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$ satisfy
--   $$
--   c\Big(\big\{q\in Q: q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p)\;\le\;\frac{\alpha\,|N'|\,B}{n}.
--   $$
--
--   A witness has two voters with private projects of cost $1$, a common project of cost $3$, and budget $B=5/\min(\alpha,1)\ge5$. GreedyCC buys the two cheap private projects, since each scores $1$ per unit cost against at most $2/3$ for the common project. It then stops because every voter is represented, even though plenty of budget remains for the common project.
--
--   So GreedyCC satisfies JR up to any project but neither $\alpha$-PJR+ nor $\alpha$-EJR+ for any $\alpha>0$. This is consistent with the paper's remark that its objective is neither efficiency nor proportionality.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant: 'its objective is neither efficiency nor proportionality'); PJR+ as in Brill & Peters (EC 2023)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_fails_alpha_pjr_plus_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
