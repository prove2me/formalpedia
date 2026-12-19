-- Prove2me | Theorems.hex_cd.hex_b2.Thm_MixedPB_available_share_at_least_budget_increment
-- name    : MixedPB.available_share_at_least_budget_increment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:06:37.062481+00:00
-- url     : https://prove2.me/theorems/cdb2735c-ab94-57f5-a96c-d0b5aacce3aa
-- title:
--   Available budget share is at least the budget increment
-- statement:
--   In a mixed voting rule, each constituent rule gets an available budget of at least the increment of its rule budget over the previous one.
--
--   Let $\mathrm{Mix} = [R_1, \dots, R_m]$ be a mixed voting rule executed on an instance $I$ with budget $B$, rule budgets $0 < B_1 \le \dots \le B_m \le B$, and pre-selected set $P_0$ with $c(P_0) \le B_1$. Let $P_k = R_k(I, B_k, P_{k-1})$ be the intermediate outcomes. For each $k \ge 2$, the available budget share
--   $$
--   \alpha_k = \frac{B_k - c(P_{k-1})}{B}
--   $$
--   of $R_k$ satisfies
--   $$
--   \frac{B_k - B_{k-1}}{B} \;\le\; \alpha_k \;\le\; \frac{B_k}{B}.
--   $$
--
--   This formalizes the remark following Definition 2 of the paper. A mixed rule can be seen as splitting the instance budget among its constituent rules, "giving rule $R_k$ a budget of at least $B_k - B_{k-1}$", while also letting $R_k$ use any budget left unspent by the earlier rules. The lower bound uses $c(P_{k-1}) \le B_{k-1}$, which holds because every constituent rule respects its rule budget. The upper bound is the gross budget share.
--
--   **Formalization Note** The stage $R_k$ is located by writing the rule list as `rs₁ ++ R' :: R :: rs₂` and the budget list as `bs₁ ++ B' :: B :: bs₂`, so $R' = R_{k-1}$ with budget $B' = B_{k-1}$, and $R = R_k$ with budget $B = B_k$. The hypothesis `hpre` identifies $P_{k-1}$ as the output of the prefix ending with $R'$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definitions 2 and 5 and the remark between them ('giving rule R_k a budget of at least B_k - B_{k-1}'; 'gross budget share B_k/B >= alpha_k')

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule
import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB

theorem available_share_at_least_budget_increment {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (R' R : VotingRule n P)
    (bs₁ bs₂ : List ℝ) (B' B : ℝ) (P₀ Pstar pre : Finset P) (α : ℝ)
    (h : IsMixedExecution I (rs₁ ++ R' :: R :: rs₂) (bs₁ ++ B' :: B :: bs₂) P₀ Pstar)
    (hpre : MixedRun I (rs₁ ++ [R']) (bs₁ ++ [B']) P₀ pre)
    (hα : AvailableShare I B pre α) :
    (B - B') / I.budget ≤ α ∧ α ≤ B / I.budget := by sorry

end MixedPB
