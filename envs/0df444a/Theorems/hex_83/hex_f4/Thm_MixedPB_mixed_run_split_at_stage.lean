-- Prove2me | Theorems.hex_83.hex_f4.Thm_MixedPB_mixed_run_split_at_stage
-- name    : MixedPB.mixed_run_split_at_stage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:05.703305+00:00
-- url     : https://prove2.me/theorems/83f4b2f9-d505-50f1-8049-a38c5f62ec72
-- title:
--   Mixed executions split uniquely at stage boundaries
-- statement:
--   A mixed-rule execution splits uniquely at any stage boundary: the intermediate outcome after the first $j$ rules depends only on those rules.
--
--   Let $\mathrm{Mix} = [R_1, \dots, R_j, R_{j+1}, \dots, R_m]$ be a mixed voting rule executed on an instance $I$ with rule budgets $[B_1, \dots, B_m]$ from the pre-selected set $P_0$, producing the outcome $P^*$. Then there is a set $P_j$ such that:
--
--   1. $P_j$ is the outcome of the prefix $[R_1, \dots, R_j]$ with budgets $[B_1, \dots, B_j]$ from $P_0$;
--   2. $P^*$ is the outcome of the suffix $[R_{j+1}, \dots, R_m]$ with budgets $[B_{j+1}, \dots, B_m]$ from $P_j$;
--   3. $P_j$ is unique: any outcome of the prefix from $P_0$ equals $P_j$.
--
--   This formalizes the sequential structure in Definition 2 of the paper, where $P_k = R_k(I, B_k, P_{k-1})$ is used as the next rule's set of pre-selected projects. It also formalizes the remark after Definition 5 that the available budget share $\alpha_k = (B_k - c(P_{k-1}))/B$ "depends on the set of projects chosen by earlier rules in the mix, and is unaffected by later rules". It is the basic tool for reasoning about one stage of a mixed rule in isolation.
--
--   **Formalization Note** Executions are the relation `MixedRun` over rule and budget lists. The hypothesis `hlen` (prefix rule and budget lists have equal length) selects the split point.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3, Definition 2 (sequential intermediate outcomes) and the remark after Definition 5 (alpha_k is unaffected by later rules)

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem mixed_run_split_at_stage {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (bs₁ bs₂ : List ℝ)
    (hlen : rs₁.length = bs₁.length) (P₀ Pstar : Finset P)
    (h : MixedRun I (rs₁ ++ rs₂) (bs₁ ++ bs₂) P₀ Pstar) :
    ∃ M, MixedRun I rs₁ bs₁ P₀ M ∧ MixedRun I rs₂ bs₂ M Pstar ∧
      ∀ M', MixedRun I rs₁ bs₁ P₀ M' → M' = M := by sorry

end MixedPB
