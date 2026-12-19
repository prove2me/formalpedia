-- Prove2me | Theorems.hex_5b.hex_e6.Thm_MixedPB_corollary_2_null_and_value_based_parts
-- name    : MixedPB.corollary_2_null_and_value_based_parts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:19:40.118175+00:00
-- url     : https://prove2.me/theorems/5be69056-0f99-5ef9-a76b-45370601aef7
-- title:
--   Corollary 2 holds for Null and Value-Based (ex-ante increase)
-- statement:
--   **Corollary 2 for the Null and Value-Based methods.**
--
--   Let $\mathcal R$ be a mixed voting rule containing an MES stage that receives the pre-selected set $P_0$, and let $B_{\mathrm{MES}}=c(P_0)+\alpha B$. Run MES with ex-ante budget increase: for a budget increment $\beta>0$ and $x\in\mathbb N$, the stage is given budget $B_{\mathrm{MES}}+x\beta$, and the pre-allocation is computed at share $\alpha_x=\alpha+x\beta/B$, giving payments $\pi$, budgets $b$ and minimum voter budget share $\alpha_{M+}$. Then:
--
--   1. **Null.** If $\pi=0$, the final outcome of $\mathcal R$ satisfies $\alpha_{M+}$-budget EJR+ up to any project.
--   2. **Value-Based.** If $\pi$ is the Value-Based payment profile (computed with MES budget $B_{\mathrm{MES}}+x\beta$) and $\alpha_x\le\alpha_{M+}$, the final outcome of $\mathcal R$ satisfies $\alpha_{M+}$-budget EJR+ up to any project.
--
--   These are the parts of Corollary 2 (Appendix D) that extend Theorems 1 and 2: "The proportionality guarantees from Theorems 1 to 3 hold for $\mathrm{MES}_M(x)$ with respect to $\alpha_{M+}$". The Theorem 3 part fails, because Theorem 3 itself is false, but the Null and Value-Based parts hold as stated.
--
--   **Formalization Note** The two conjuncts are verbatim copies of the second and third conjuncts of the platform statement `corollary_2_ex_ante_budget_increase`, whose fourth (Equal-Split / Theorem 3) conjunct is refuted.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Appendix D, Corollary 2 (PDF p. 31): "The proportionality guarantees from Theorems 1 to 3 hold for MES_M(x) with respect to alpha_M+", restricted to Theorems 1 and 2.

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem corollary_2_null_and_value_based_parts :
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P) (B_MES α β αPlus : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b → IsNullPayment π →
      IsMinimumVoterBudgetShare I π b αPlus → IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) ∧
    (∀ {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
      (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
      (initial final : Finset P) (R : VotingRule n P)
      (B_MES α β αPlus vstar : ℝ) (x : ℕ)
      (pre mesOut : Finset P) (π b : Fin n → ℝ),
      0 < β → B_MES = costSet I pre + α * I.budget →
      IsMixedExecution I rules budgets initial final →
      HasStage I rules budgets initial final R (B_MES + (x : ℝ) * β) pre mesOut →
      IsExAnteIncrease I pre α β x π b →
      IsValueBasedPayment I I.cost (B_MES + (x : ℝ) * β) pre π vstar →
      IsMinimumVoterBudgetShare I π b αPlus → IncreasedShare I α β x ≤ αPlus →
      IsCostMESOutcome I pre b mesOut →
      EJRPlus I αPlus final) := by sorry

end MixedPB
