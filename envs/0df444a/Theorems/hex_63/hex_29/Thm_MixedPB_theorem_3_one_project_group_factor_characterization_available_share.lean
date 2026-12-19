-- Prove2me | Theorems.hex_63.hex_29.Thm_MixedPB_theorem_3_one_project_group_factor_characterization_available_share
-- name    : MixedPB.theorem_3_one_project_group_factor_characterization_available_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:43:22.261942+00:00
-- url     : https://prove2.me/theorems/6329d8c3-e56d-5eb3-800d-bdf691e98650
-- title:
--   Theorem 3, one project, groups of at most g: factor (g+1)/(2g) is exact for the available share
-- statement:
--   **The optimal one-project factor for groups of at most $g$ voters is $\frac{g+1}{2g}$ also relative to the available share.**
--
--   Consider the rule that runs Greedy (either variant) with budget $B_G\ge0$ from $\emptyset$, obtaining $P_0$. It then runs MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi$;
--   - any pre-allocation profile $b$ with available budget share $\alpha$ (Definition 7).
--
--   Let $g\ge1$ and $\theta\in\mathbb R$. The following are equivalent:
--
--   1. for every instance and execution, every nonempty group $N'$ with $|N'|\le g$, and every project $q\notin P^*$ approved by all of $N'$, some $i\in N'$ satisfies
--   $$
--   c(A_i\cap P^*)+c(q)>\theta\,\alpha\,\frac{|N'|\,B}{n};
--   $$
--   2. $\theta\le\frac{g+1}{2g}$.
--
--   This is the available-share counterpart of the same characterization with the minimum voter budget share $\alpha_E$ in place of $\alpha$. Since $\alpha\le\alpha_E$, the guarantee is weaker on the $\alpha$ scale, yet the exact factor does not change: $1$ for single voters, $\frac34$ for pairs, $\frac23$ for groups of at most three, decreasing to $\frac12$.
--
--   **Formalization Note** The statement quantifies over finite project types in `Type`. The available share $\alpha$ is the one attached to the pre-allocation profile by `IsPreallocationProfile`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Equal-Split), Definition 7 (available share alpha), Definition 9 (alpha_E), Observation 2 (alpha <= alpha_E).

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_one_project_group_factor_characterization_available_share
    (g : ℕ) (hg : 1 ≤ g) (θ : ℝ) :
    (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (N' : Finset (Fin n)) (hne : N'.Nonempty) (hcard : N'.card ≤ g)
      (q : P) (hq : q ∈ commonApproved I N' \ Pstar),
      ∃ i ∈ N', α * θ * (N'.card : ℝ) * I.budget / (n : ℝ) <
        costSatisfaction I i Pstar + I.cost q) ↔ θ ≤ ((g : ℝ) + 1) / (2 * g) := by sorry

end MixedPB
