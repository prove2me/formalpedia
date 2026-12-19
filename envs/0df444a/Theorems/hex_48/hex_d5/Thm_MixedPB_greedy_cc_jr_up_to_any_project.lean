-- Prove2me | Theorems.hex_48.hex_d5.Thm_MixedPB_greedy_cc_jr_up_to_any_project
-- name    : MixedPB.greedy_cc_jr_up_to_any_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:41:15.353638+00:00
-- url     : https://prove2.me/theorems/48d51b7c-8a29-5475-809f-f37d6de36bee
-- title:
--   GreedyCC satisfies JR up to any project
-- statement:
--   Greedy Chamberlin–Courant (GreedyCC) satisfies justified representation up to any project.
--
--   Let $P^*$ be any GreedyCC outcome with budget $B$ and no pre-selected projects, under any tie-breaking. Let $N'\subseteq N$ be a nonempty group none of whose members approves any project of $P^*$. Then every project $p\notin P^*$ approved by all members of $N'$ is expensive:
--
--   $$
--   c(p)\;>\;\frac{|N'|\,B}{n}.
--   $$
--
--   Equivalently, a cohesive group that is entitled to a commonly approved project, that is, one with $c(p)\le |N'|B/n$, always has at least one represented member.
--
--   This is the guarantee one expects from a rule that greedily minimizes the number of unrepresented voters. It complements `MixedPB.greedy_cc_fails_alpha_ejr_plus_for_every_alpha`: GreedyCC protects groups from being left entirely unrepresented, but offers no EJR+ guarantee for any $\alpha>0$.
--
--   **Formalization Note** GreedyCC outcomes are given by `IsGreedyCCOutcome` from the definition module `Def_MixedPB_GreedyCC`, which allows arbitrary tie-breaking. Voter $i$ is unrepresented in $P^*$ when $A_i\cap P^*=\emptyset$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant paragraph: greedily minimizes the fraction of voters with zero satisfaction); justified representation in the PB sense (cf. Definition 3 with zero satisfaction)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_jr_up_to_any_project {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Q : Finset P) (hQ : IsGreedyCCOutcome I I.budget ∅ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
      ∀ p ∈ commonApproved I N' \ Q, (N'.card : ℝ) * I.budget / (n : ℝ) < I.cost p := by sorry

end MixedPB
