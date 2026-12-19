-- Prove2me | Theorems.hex_d4.hex_ea.Thm_MixedPB_theorem_3_equal_split_half_strong_ejr_plus
-- name    : MixedPB.theorem_3_equal_split_half_strong_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:27:13.550671+00:00
-- url     : https://prove2.me/theorems/d4eac979-c49d-54aa-b9ab-6760c0e493f8
-- title:
--   Theorem 3 with standard Greedy: $\tfrac12\alpha_E$-budget Strong EJR+ up to any project
-- statement:
--   **Greedy followed by MES with Equal-Split satisfies $\tfrac12\alpha_E$-budget Strong EJR+ up to any project, and $\tfrac12$ is best possible.**
--
--   Run Greedy (standard or with early stopping, any tie-breaking) with budget $B_G\ge0$ from $\emptyset$, and let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments;
--   - any pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then the outcome $P^*$ satisfies $\tfrac12\alpha_E$-budget Strong EJR+ up to any project (Definition 11, cost satisfaction). That is, for every project $p\notin P^*$ and every group $N'$ with $N'\cap N_p\neq\emptyset$, some $i\in N'$ satisfies
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\frac{c(q)}{\max\{|N'\cap N_q|,\,|N'\cap N_p|\}}\;>\;\frac12\,\alpha_E\,\frac{B}{n}.
--   $$
--
--   The factor is optimal. Strong EJR+ implies EJR+ up to one project, and [for every $\theta>\tfrac12$ the rule violates $\theta\alpha_E$-budget EJR+ up to one project](p2m:theorem/5b1ae59e-b20f-5241-b0b5-fedc6bf67c27). This strengthens [the $\tfrac12$ guarantee for EJR+ up to one project](p2m:theorem/f7832587-bbb3-5d23-91a0-322debf7ecca). With early-stopping Greedy the full factor $\alpha_E$ holds ([early stopping](p2m:theorem/15433bbe-789c-58fb-9312-e012ae9b095f)), so the loss is caused by standard Greedy's low-support purchases.
--
--   **Formalization Note** The satisfaction structure is cost satisfaction, `⟨I.cost, I.cost_pos⟩`, and the factor is `αE * (1 / 2)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation), Definitions 7-9 and 11 (Strong EJR+ up to any project); strengthening with exact factor 1/2.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_equal_split_half_strong_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ (αE * (1 / 2)) Pstar := by sorry

end MixedPB
