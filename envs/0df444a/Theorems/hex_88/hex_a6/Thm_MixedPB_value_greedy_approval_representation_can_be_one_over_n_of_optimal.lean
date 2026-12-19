-- Prove2me | Theorems.hex_88.hex_a6.Thm_MixedPB_value_greedy_approval_representation_can_be_one_over_n_of_optimal
-- name    : MixedPB.value_greedy_approval_representation_can_be_one_over_n_of_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:29:12.884535+00:00
-- url     : https://prove2.me/theorems/88a611d2-5fb5-5ff6-a9d0-2b2e95b50947
-- title:
--   Value-Greedy (approval satisfaction) can represent only one voter
-- statement:
--   Value-Greedy (Section 7.2) with approval satisfaction $\mu\equiv1$ can perform as badly as possible on the represented-voters measure (Definition 16).
--
--   For every number of voters $n\ge1$, there is an instance $I$ with budget $B$ with the following properties.
--   1. Value-Greedy for $\mu\equiv1$, started from $\emptyset$, has an outcome.
--   2. Every such outcome $Q$ represents exactly one voter.
--   3. Some set $S$ with $c(S)\le B$ represents every voter.
--
--   The rule maximizes $|N_p|/c(p)$, which favours a very cheap project approved by a single voter over a consensus project. The cheap project then makes the consensus project unaffordable. Sequential Phragmén and Greedy-CC behave the same way on such instances. Standard Greedy ($\mu=c$) instead picks the consensus project here, which shows that the choice of satisfaction function matters for representation.
--
--   **Formalization Note** The witness has budget $1$, a project $y$ of cost $1$ approved by all voters (value $n$), and a project $a$ of cost $1/(2n)$ approved by voter $1$ (value $2n$). Every outcome is $\{a\}$, while $\{y\}$ is affordable and represents everybody.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (Greedy by value for money) and Definition 16 (fraction of represented voters).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem value_greedy_approval_representation_can_be_one_over_n_of_optimal (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsValueGreedyOutcome I (fun _ => 1) I.budget ∅ Q) ∧
      (∀ Q, IsValueGreedyOutcome I (fun _ => 1) I.budget ∅ Q → (representedVoters I Q).card = 1) ∧
      ∃ S : Finset (Fin m), costSet I S ≤ I.budget ∧ representedVoters I S = Finset.univ := by sorry

end MixedPB
