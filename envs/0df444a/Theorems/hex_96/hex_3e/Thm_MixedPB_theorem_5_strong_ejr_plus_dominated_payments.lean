-- Prove2me | Theorems.hex_96.hex_3e.Thm_MixedPB_theorem_5_strong_ejr_plus_dominated_payments
-- name    : MixedPB.theorem_5_strong_ejr_plus_dominated_payments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:16:23.189651+00:00
-- url     : https://prove2.me/theorems/963e71b1-4d0c-55a8-a149-922dc13f6b63
-- title:
--   Theorem 5 for all payments dominated by voter-specific Value-Based prices
-- statement:
--   This strengthens Theorem 5 of the paper (Strong EJR+ up to any project for Value-Based). The guarantee holds for **every** pre-allocation payment scheme that charges each voter, project by project, at most the voter-specific Value-Based price.
--
--   **Setting.** Let $I$ be a participatory-budgeting instance with budget $B$, let $\mu(q)>0$ be satisfaction values, and let $v(q)=|N_q|\mu(q)/c(q)$. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$;
--   - MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - outcome $P^*$ of the MES stage, for any tie-breaking.
--
--   A project $q\notin P_0$ is *eligible* if $c(U(q))+c(q)\le B_{MES}$, where $U(q)=\{q'\in P_0:v(q')\ge v(q)\}$. Let
--   $$
--   v_i^*=\max\{v(q): q\in A_i \text{ eligible}\}\qquad(v_i^*=0\text{ if there is none}).
--   $$
--   Suppose voter $i$ pays $x_{iq}$ for each $q\in P_0\cap A_i$, with
--   $$
--   0\le x_{iq}\le\frac{\mu(q)}{\max\{v(q),v_i^*\}},\qquad \pi_i=\sum_{q\in P_0\cap A_i}x_{iq}.
--   $$
--   The MES voter budgets $(b_i)$ are obtained from $(\pi_i)$ by the rebalancing step of Definition 7. Let $\alpha_M$ be the resulting minimum voter budget share (Definition 9), and assume $\alpha\le\alpha_M$.
--
--   **Conclusion.** The final outcome satisfies $\alpha_M$-budget Strong EJR+ up to any project (Definition 11).
--
--   **Special cases.**
--
--   1. $x_{iq}=0$ gives the Null method.
--   2. $x_{iq}=\mu(q)/\max\{v(q),v^*\}$ is the Value-Based method of Theorem 5, which qualifies because $v^*\ge v_i^*$.
--   3. $x_{iq}=\mu(q)/\max\{v(q),v_i^*\}$ is the voter-specific method of Appendix C.
--
--   So one statement covers all three guarantees, and any payment rule in between inherits the guarantee with respect to its own minimum voter budget share.
--
--   **Formalization Note** The thresholds $v_i^*$ are characterized by the hypothesis `hw`; per-project payments are `x i q`.
-- source:
--   Generalization of Theorem 5 (Strong EJR+ for Value-Based, Section 7.2) of Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), covering Theorem 1-style Null payments and the voter-specific thresholds of Appendix C; arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_5_strong_ejr_plus_dominated_payments {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV : ℝ)
    (pre mesOut : Finset P) (π b w : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hw : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p) ∧ w i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre p ∧
          projectValue I G.μ p = w i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I G.μ B_MES pre q →
          projectValue I G.μ q ≤ w i))
    (x : Fin n → P → ℝ)
    (hx : ∀ i q, 0 ≤ x i q ∧ x i q ≤ G.μ q / max (projectValue I G.μ q) (w i))
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i, x i q)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αV final := by sorry

end MixedPB
