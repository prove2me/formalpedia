-- Prove2me | Theorems.hex_5a.hex_fd.Thm_MixedPB_appendix_c_theorem_5_voter_specific_thresholds
-- name    : MixedPB.appendix_c_theorem_5_voter_specific_thresholds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:09:38.312383+00:00
-- url     : https://prove2.me/theorems/5afde6d4-63dc-5a1f-8b7a-2974f629bb62
-- title:
--   Theorem 5 with voter-specific threshold values (Appendix C)
-- statement:
--   This is Theorem 5 of the paper (Strong EJR+ up to any project for the Value-Based pre-allocation method) in the voter-specific variant of Appendix C. It shows that replacing the universal threshold value $v^*$ by per-voter thresholds $v_i^*$ keeps the guarantee.
--
--   **Setting.** Let $I$ be a participatory-budgeting instance with budget $B$ and voters $N=\{1,\dots,n\}$, and let $\mu(q)>0$ be a satisfaction value for each project $q$. Let $v(q)=|N_q|\,\mu(q)/c(q)$ be the value of $q$. Consider a mixed voting rule whose MES stage receives:
--
--   - pre-selected projects $P_0$ (the previous stage's outcome);
--   - MES budget $B_{MES}$ and available share $\alpha=(B_{MES}-c(P_0))/B$;
--   - outcome $P^*$ of the MES stage, for some tie-breaking.
--
--   A project $q\notin P_0$ is *eligible* if $c(U(q))+c(q)\le B_{MES}$, where $U(q)=\{q'\in P_0: v(q')\ge v(q)\}$. For every voter $i$, let
--   $$
--   v_i^*=\max\{v(q)\;:\;q\in A_i,\ q\text{ eligible}\}\qquad(v_i^*=0\text{ if there is no such }q).
--   $$
--   Voter $i$ pays for the pre-selected projects
--   $$
--   \pi_i=\sum_{q\in P_0\cap A_i}\frac{\mu(q)}{\max\{v(q),v_i^*\}} .
--   $$
--   The voter budgets $(b_i)$ for MES are obtained from the payments $(\pi_i)$ by the rebalancing step of Definition 7. Let $\alpha_v$ be the resulting minimum voter budget share (Definition 9), and assume $\alpha\le\alpha_v$.
--
--   **Conclusion.** The final outcome of the mixed rule satisfies $\alpha_v$-budget Strong EJR+ up to any project (Definition 11). That is, for every project $p\notin P^*$ and every group $N'\subseteq N$ with $N'\cap N_p\ne\emptyset$, some voter $i\in N'$ has
--   $$
--   \sum_{q\in(P^*\cup\{p\})\cap A_i}\mu(q)\min\Big\{\frac{c(q)}{|N'\cap N_q|\,\mu(q)},\frac{c(p)}{|N'\cap N_p|\,\mu(p)}\Big\}>\alpha_v\frac{B}{n}.
--   $$
--
--   Appendix C claims this guarantee, which is (weakly) stronger than Theorem 5's because $v_i^*\le v^*$. It suggests splitting the proof of Theorem 5 on whether $v(p)\le\min_{i\in N'}v_i^*$. That split leaves a configuration uncovered. The statement nevertheless holds with the split "is $p$ eligible or not".
--
--   **Formalization Note** The thresholds are characterized by the hypothesis `hw`, and the payments by `hπ`. Satisfaction values come from `GeneralSatisfaction`. The conclusion is `StrongEJRPlus` from `Def_MixedPB_GeneralSatisfaction`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix C (voter-specific threshold values v*_i, 'without sacrificing the guarantees in Theorems 2 and 5'); Theorem 5 (Strong EJR+ for Value-Based) and Definition 11; arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem appendix_c_theorem_5_voter_specific_thresholds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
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
    (hπ : π = fun i => ∑ q ∈ pre ∩ I.approvals i,
      G.μ q / max (projectValue I G.μ q) (w i))
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hprinted : α ≤ αV)
    (hmes : IsMESOutcome I G.μ pre b mesOut) :
    StrongEJRPlus I G αV final := by sorry

end MixedPB
