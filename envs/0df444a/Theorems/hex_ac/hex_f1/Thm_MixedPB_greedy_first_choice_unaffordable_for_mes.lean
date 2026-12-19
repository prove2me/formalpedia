-- Prove2me | Theorems.hex_ac.hex_f1.Thm_MixedPB_greedy_first_choice_unaffordable_for_mes
-- name    : MixedPB.greedy_first_choice_unaffordable_for_mes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:08:00.844363+00:00
-- url     : https://prove2.me/theorems/acf19d18-50d4-5d4a-aefe-dbee709efca0
-- title:
--   Greedy's first choice can be unaffordable for MES
-- statement:
--   Greedy's first selection can be a project that MES cannot buy at all. This illustrates why the paper mixes the two rules: Greedy chases support, while MES only funds projects that their supporters can pay for out of their proportional shares.
--
--   Consider $n=3$ voters, budget $B=3$, and two projects:
--   1. $a$ of cost $\tfrac52$, approved by voters $1$ and $2$;
--   2. $b$ of cost $\tfrac12$, approved by voter $3$.
--
--   Then:
--   - **Greedy** (Section 2) selects an affordable project with the largest number of supporters. Both projects fit into $B$, and $a$ has more supporters, so Greedy's first choice is $a$, and it is the only possible first choice.
--   - **MES** starts every voter with $B/n=1$. The supporters of $a$ hold only $2<\tfrac52=c(a)$, so $a$ is not purchasable. MES's first selection is $b$, at price $\rho=1$, and it is the only possible one.
--
--   So the first project chosen by Greedy would consume $\tfrac56$ of the budget for a group holding only $\tfrac23$ of the voters. MES instead respects each group's proportional share.
--
--   **Formalization Note** Greedy's first step is `MaxSupportAffordable I I.budget ∅`, and MES's first step is `MESSelects I I.cost` from the state with nothing selected and budgets `I.budget / 3` (cost satisfaction).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Preliminaries: Greedy and the Method of Equal Shares, PDF p. 3).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_first_choice_unaffordable_for_mes :
    ∃ (I : Instance 3 (Fin 2)) (a b : Fin 2), a ≠ b ∧
      -- standard Greedy's first choice is `a`, and it is the only possible one
      MaxSupportAffordable I I.budget ∅ a ∧
      (∀ r, MaxSupportAffordable I I.budget ∅ r → r = a) ∧
      -- MES from equal budgets B/n cannot buy `a` and selects `b`
      ¬ MESPurchasable I ⟨∅, fun _ => I.budget / 3⟩ a ∧
      (∃ ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ b ρ) ∧
      (∀ r ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ r ρ → r = b) := by sorry

end MixedPB
