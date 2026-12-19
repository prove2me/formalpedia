-- Prove2me | Theorems.hex_bc.hex_ae.Thm_MixedPB_theorem_2_without_share_hypothesis
-- name    : MixedPB.theorem_2_without_share_hypothesis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:53:12.185932+00:00
-- url     : https://prove2.me/theorems/bcae5828-91eb-5d7f-9030-efd43908d3fa
-- title:
--   Theorem 2 without the hypothesis α ≤ α^VB
-- statement:
--   Theorem 2 holds without its explicit hypothesis $\alpha^{\mathrm{Value\text{-}Based}}\ge\alpha$, because that inequality is automatic.
--
--   **Source.** Theorem 2 (the main theoretical result) states: consider a mixed voting rule containing $\mathrm{MES}^{\mathrm{Value\text{-}Based}}$ with available budget share $\alpha$ and minimum voter budget share $\alpha^{\mathrm{Value\text{-}Based}}\ge\alpha$. Then the outcome satisfies $\alpha^{\mathrm{Value\text{-}Based}}$-budget EJR+ up to any project.
--
--   **This statement.** The same conclusion holds with the hypothesis $\alpha^{\mathrm{Value\text{-}Based}}\ge\alpha$ removed. With nonnegative payments, the uniform profile $b_i=\alpha B/n$ is a feasible competitor in the rebalancing step, so the rebalanced minimum endowment is at least $\alpha B/n$. This is the lower bound of Observation 2, and it needs only $\pi_i\ge0$.
--
--   So for a mixed rule containing $\mathrm{MES}^{\mathrm{Value\text{-}Based}}$, the outcome always satisfies $\alpha^{\mathrm{Value\text{-}Based}}$-budget EJR+ up to any project, with no condition on the shares.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Theorem 2 (PDF p. 11) and Observation 2 (lower bound alpha <= alpha^M); arXiv 2606.23320v2

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_2_without_share_hypothesis
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I I.cost B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by sorry

end MixedPB
