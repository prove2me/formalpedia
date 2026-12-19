-- Prove2me | Theorems.hex_b8.hex_6e.Thm_MixedPB_theorem_3_fails_for_available_share_at_nine_tenths
-- name    : MixedPB.theorem_3_fails_for_available_share_at_nine_tenths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:39:22.844337+00:00
-- url     : https://prove2.me/theorems/b86e5083-2a42-52e9-84a5-1dc8c8f5cba9
-- title:
--   Theorem 3 fails even with the available share: no $\theta\alpha$ guarantee for $\theta\ge 9/10$
-- statement:
--   **Theorem 3 cannot be repaired by replacing $\alpha^{\mathrm{Equal\text{-}Split}}$ with the available budget share $\alpha$.**
--
--   Theorem 3 of the paper claims the following. Run Greedy (budget $B_G$, from $\emptyset$) to get $P_0$. Then run $\mathrm{MES}^{\mathrm{Equal\text{-}Split}}$ with MES budget $B_{MES}$, available share
--   $$
--   \alpha=\frac{B_{MES}-c(P_0)}{B},
--   $$
--   and rebalanced budgets (Definition 7). The final outcome then satisfies $\alpha^{\mathrm{Equal\text{-}Split}}$-budget EJR+ up to any two projects.
--
--   This statement says that even the *weaker* guarantee with the available share $\alpha\le\alpha^{\mathrm{Equal\text{-}Split}}$ (Observation 2) fails, by a constant factor. For every $\theta\ge 9/10$ it is **not** true that every such execution satisfies $\theta\alpha$-budget EJR+ up to any two projects (Definition 8).
--
--   The counterexample has $n=107$ voters, $B=214$, $B_G=5.03$, $B_{MES}=214$, and five projects:
--
--   1. $p_1,p_2$ of cost $1$, approved by voters $0,1,2,3$;
--   2. $F$ of cost $4.04$, approved by voters $0,4,5,6$;
--   3. $q$ of cost $0.99$, approved by voter $0$ only;
--   4. $E$ of cost $5.01$, approved by voters $1,2,3$.
--
--   How the execution unfolds:
--
--   - **Greedy.** It takes $F$ (support $4$, tied with $p_1,p_2$ and broken towards the larger project). After that, $p_1$ and $p_2$ no longer fit, and Greedy adds the low-support project $q$.
--   - **Equal-Split.** Voter $0$ is charged $1.01+0.99=2$, which is the whole water level $L=2$, so voter $0$ enters MES with budget $0$.
--   - **MES.** It buys $E$ at rate $1/3$ (tied with $p_1,p_2$ and broken towards the larger project). This leaves voters $1,2,3$ with $0.33$ each, too little for $p_1$ or $p_2$.
--
--   The group $N'=\{0,1,2,3\}$ with $Q=\{p_1,p_2\}$ then violates $\theta\alpha$-budget EJR+ up to two projects.
--
--   Together with the fact that $\alpha\le\alpha^{\mathrm{Equal\text{-}Split}}$, this shows the failure of Theorem 3 is not an artefact of the particular share $\alpha^{\mathrm{Equal\text{-}Split}}$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (PDF p. 12), Observation 2, Definitions 7-9; counterexample constructed for this platform

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_fails_for_available_share_at_nine_tenths (θ : ℝ) (hθ : 9 / 10 ≤ θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (GreedyR MESR : VotingRule n P)
      (later : List (VotingRule n P)) (B_G B_MES : ℝ) (laterBudgets : List ℝ)
      (pre mesOut final : Finset P) (π b : Fin n → ℝ)
      (hmix : IsMixedExecution I (GreedyR :: MESR :: later)
        (B_G :: B_MES :: laterBudgets) ∅ final)
      (hgreedyRule : GreedyR I B_G ∅ = pre)
      (hgreedy : IsGreedyOutcome I .standard B_G ∅ pre)
      (hmesRule : MESR I B_MES pre = mesOut)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre
        ((B_MES - costSet I pre) / I.budget) π b)
      (hmes : IsCostMESOutcome I pre b mesOut),
      EJRPlusK I (θ * ((B_MES - costSet I pre) / I.budget)) 2 final) := by sorry

end MixedPB
