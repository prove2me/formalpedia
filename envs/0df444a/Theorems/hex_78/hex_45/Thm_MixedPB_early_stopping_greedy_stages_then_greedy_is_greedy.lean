-- Prove2me | Theorems.hex_78.hex_45.Thm_MixedPB_early_stopping_greedy_stages_then_greedy_is_greedy
-- name    : MixedPB.early_stopping_greedy_stages_then_greedy_is_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:33.040686+00:00
-- url     : https://prove2.me/theorems/78456f9f-7acc-51c3-96e0-dce4abc751df
-- title:
--   Early-stopping Greedy stages followed by Greedy give Greedy
-- statement:
--   Any number of early-stopping Greedy stages followed by a standard Greedy stage always produces a standard Greedy outcome.
--
--   Let $I$ be a participatory budgeting instance. Let $R_1, \dots, R_k$ be voting rules that each implement Greedy with early stopping: for every rule budget $B'$ and pre-selected set $S$, the set $R_j(I, B', S)$ is a possible outcome of early-stopping Greedy started at $S$ with budget $B'$. Let $G$ be a voting rule implementing standard Greedy in the same sense. Consider the mixed rule
--   $$
--   \mathrm{Mix} = [R_1, \dots, R_k, G]
--   $$
--   with rule budgets $B_1 \le B_2 \le \dots \le B_k \le B$. If $P^*$ is the outcome of running $\mathrm{Mix}$ from the pre-selected set $P_0$, then $P^*$ is a possible outcome of standard Greedy started at $P_0$ with budget $B$:
--   $$
--   P^* \in \mathrm{Greedy}(B, P_0).
--   $$
--
--   This generalizes the paper's remark that, if the first Greedy in $[\mathrm{Greedy}, \mathrm{Greedy}]$ uses early stopping, the mixed rule is identical to the non-mixed Greedy rule; that remark is the case $k = 1$. Each early-stopping stage only adds projects that standard Greedy with the larger final budget would also add at that point. Any prefix of early-stopping Greedy stages therefore leaves the final outcome within the outcomes of plain Greedy with the last budget.
--
--   **Formalization Note** Rules are deterministic functions (`VotingRule`), each assumed to return a valid tie-breaking of the corresponding Greedy run relation. The mixed execution is the platform's `MixedRun` relation, and the non-decreasing budget schedule is the hypothesis `(bs ++ [B]).Pairwise (· ≤ ·)`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself' (k=1 case stated there); mixed rules as in Definition 2 (Section 3)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem early_stopping_greedy_stages_then_greedy_is_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Rs : List (VotingRule n P))
    (hR : ∀ R ∈ Rs, ∀ B S, IsGreedyOutcome I .earlyStopping B S (R I B S))
    (G : VotingRule n P) (hG : ∀ B S, IsGreedyOutcome I .standard B S (G I B S))
    (bs : List ℝ) (B : ℝ) (hsched : (bs ++ [B]).Pairwise (· ≤ ·))
    (P₀ Pstar : Finset P) (h : MixedRun I (Rs ++ [G]) (bs ++ [B]) P₀ Pstar) :
    IsGreedyOutcome I .standard B P₀ Pstar := by sorry

end MixedPB
