-- Prove2me | Theorems.hex_b9.hex_70.Thm_MixedPB_full_representation_can_force_arbitrarily_small_utilitarian_ratio
-- name    : MixedPB.full_representation_can_force_arbitrarily_small_utilitarian_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:03:17.013773+00:00
-- url     : https://prove2.me/theorems/b970c59f-9621-5337-a366-441185904998
-- title:
--   Full representation can force an arbitrarily small utilitarian ratio
-- statement:
--   Full representation and utilitarian welfare can be in arbitrarily strong conflict.
--
--   For every $\varepsilon>0$ there is a participatory-budgeting instance $I$ with two voters, budget $B$ and cost satisfaction, together with feasible outcomes $S_0$ and $S_{\mathrm{opt}}$, such that:
--
--   1. $S_0$ represents every voter, so full representation is achievable;
--   2. $\mathrm{sw}(S_{\mathrm{opt}})>0$;
--   3. every feasible outcome $S$ that represents every voter has
--   $$\mathrm{sw}(S)\le\varepsilon\cdot\mathrm{sw}(S_{\mathrm{opt}}).$$
--
--   Here $\mathrm{sw}(S)=\sum_{i\in N}c(S\cap A_i)$ is utilitarian welfare and $c(S)\le B$ is feasibility.
--
--   Consequently, no voting rule can guarantee both full representation (fraction of represented voters equal to $1$, Definition 16) and any constant utilitarian ratio (Section 2). This quantifies the tension between welfare and representation that mixed rules are designed to balance.
--
--   **Formalization Note** The instance has budget $1$. Voter $1$ approves a project of cost $1$ and a project of cost $\delta$; voter $2$ approves only a project of cost $\delta$. Here $\delta=\min(\varepsilon/2,1/4)$, $S_0$ is the set of the two cheap projects, and $S_{\mathrm{opt}}$ is the singleton of the expensive project.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (utilitarian welfare and utilitarian ratio) and Definition 16 (fraction of represented voters); trade-off motivating the Section 6 experiments.

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem full_representation_can_force_arbitrarily_small_utilitarian_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ (I : Instance 2 (Fin 3)) (S₀ Sopt : Finset (Fin 3)),
      FeasibleAt I I.budget S₀ ∧ (∀ i, (I.approvals i ∩ S₀).Nonempty) ∧
      FeasibleAt I I.budget Sopt ∧ 0 < welfare I Sopt ∧
      ∀ S, FeasibleAt I I.budget S → (∀ i, (I.approvals i ∩ S).Nonempty) →
        welfare I S ≤ ε * welfare I Sopt := by sorry

end MixedPB
