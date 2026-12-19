-- Prove2me | Theorems.hex_6b.hex_9c.Thm_MixedPB_greedy_cc_mixed_jr_up_to_any_project
-- name    : MixedPB.greedy_cc_mixed_jr_up_to_any_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:13:12.339395+00:00
-- url     : https://prove2.me/theorems/6b9cdbf9-d23b-53b9-8083-036bc50079aa
-- title:
--   Mixed GreedyCC satisfies $\alpha$-budget JR up to any project
-- statement:
--   This is a justified-representation guarantee for the mixed rule *pre-selection followed by Greedy Chamberlin–Courant*.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, positive costs $c$, and budget $B$. Let $P_0$ be any pre-selected set and $\alpha\in\mathbb R$. Following the paper, GreedyCC is adapted by starting from $P_0$ with total budget $c(P_0)+\alpha B$. At each step it adds an affordable project that maximizes the number of still-unrepresented supporters per unit cost. It stops when no project is affordable or every voter is represented.
--
--   Let $Q$ be any outcome. Let $N'\subseteq N$ be a nonempty group whose members all have $A_i\cap Q=\emptyset$, and let $p\notin Q$ be approved by every member of $N'$. Then
--
--   $$
--   \frac{\alpha\,|N'|\,B}{n}\;<\;c(p).
--   $$
--
--   In words, mixed GreedyCC satisfies JR up to any project for the budget $\alpha B$ it controls. No unrepresented group can jointly afford, from its proportional share of $\alpha B$, a commonly approved project that was left out.
--
--   The paper notes that GreedyCC needs no adjustment to work with a pre-selected set and gives no theoretical guarantee for it. This theorem supplies one, for every pre-selected set.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 and Appendix E (Greedy Chamberlin-Courant paragraph: no adjustment needed for pre-selected projects); JR in the PB sense (Aziz, Lee, Talmon 2018)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_mixed_jr_up_to_any_project {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (P₀ Q : Finset P)
    (hQ : IsGreedyCCOutcome I (costSet I P₀ + α * I.budget) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
      ∀ p ∈ commonApproved I N' \ Q, α * (N'.card : ℝ) * I.budget / (n : ℝ) < I.cost p := by sorry

end MixedPB
