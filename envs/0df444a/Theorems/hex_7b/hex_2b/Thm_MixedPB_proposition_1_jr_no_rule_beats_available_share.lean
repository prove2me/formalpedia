-- Prove2me | Theorems.hex_7b.hex_2b.Thm_MixedPB_proposition_1_jr_no_rule_beats_available_share
-- name    : MixedPB.proposition_1_jr_no_rule_beats_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:57:29.298783+00:00
-- url     : https://prove2.me/theorems/7b2b0b3b-5274-5505-aefc-190af5e5b153
-- title:
--   Proposition 1 for JR: no rule beats its available budget share
-- statement:
--   This is the JR analogue of Proposition 1: no rule can guarantee justified representation for more than its available budget share.
--
--   Let $0\le\alpha<1$ and $\alpha'>\alpha$. There exist an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$) and a pre-selected set $P_0$ with $c(P_0)=(1-\alpha)B$ with the following property. *Every* feasible outcome $Q\supseteq P_0$ (with $c(Q)\le B$) violates $\alpha'$-budget JR up to any project. That is, there are a nonempty group $N'$ of voters all unrepresented in $Q$ ($A_i\cap Q=\emptyset$ for $i\in N'$) and a project $p\notin Q$ approved by all of $N'$ with
--
--   $$
--   c(p)\;\le\;\frac{\alpha'\,|N'|\,B}{n}.
--   $$
--
--   The witness is the same as for the PJR+ version. It shows that the $(1-\alpha_G)$-budget JR guarantee of Greedy followed by GreedyCC is optimal in its budget share.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 1 (stated there for efficiency up to one project and EJR+ up to any project); JR variant

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem proposition_1_jr_no_rule_beats_available_share (α α' : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hαα : α < α') :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      costSet I P₀ = (1 - α) * I.budget ∧
      ∀ Q : Finset (Fin m), P₀ ⊆ Q → costSet I Q ≤ I.budget →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ (∀ i ∈ N', I.approvals i ∩ Q = ∅) ∧
          ∃ p ∈ commonApproved I N' \ Q, I.cost p ≤ α' * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
