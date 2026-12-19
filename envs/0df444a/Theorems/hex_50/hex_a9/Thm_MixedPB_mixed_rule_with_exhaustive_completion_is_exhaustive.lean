-- Prove2me | Theorems.hex_50.hex_a9.Thm_MixedPB_mixed_rule_with_exhaustive_completion_is_exhaustive
-- name    : MixedPB.mixed_rule_with_exhaustive_completion_is_exhaustive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:10:57.249764+00:00
-- url     : https://prove2.me/theorems/50a980a2-ca0c-5790-8ce5-9124da1ac90b
-- title:
--   Mixed rules with an exhaustive completion are exhaustive
-- statement:
--   A mixed voting rule whose last constituent is an exhaustive rule produces an exhaustive outcome for its final rule budget.
--
--   Let $\mathrm{Mix} = [R_1, \dots, R_{m-1}, R]$ be a mixed voting rule executed on an instance $I$ with rule budgets $0 < B_1 \le \dots \le B_{m-1} \le B_m \le B$ from a pre-selected set $P_0$ with $c(P_0) \le B_1$. Suppose the last rule $R$ is exhaustive: on every admissible input it returns a set to which no further project can be added within its rule budget. Then the outcome $P^*$ of $\mathrm{Mix}$ is exhaustive at $B_m$:
--   $$
--   c(P^*) + c(p) > B_m \qquad \text{for every project } p \notin P^*.
--   $$
--
--   This formalizes the role of completion methods in the paper (Introduction and Section 3). Completion methods "are designed to extend an outcome of another rule and make it exhaustive", and they fit the framework as a final rule. For instance, the experiments use $[\mathrm{Greedy}, \mathrm{MES}^{M}, \mathrm{Greedy}]$ with rule budgets $[\alpha_G B, B, B]$. The final Greedy completes MES, so the outcome is exhaustive at $B$ whatever the earlier stages did.
--
--   **Formalization Note** The admissibility of the last stage's input ($c(P_{m-1}) \le B_m$) is derived from the mixed execution, since every constituent voting rule respects its own budget.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Introduction (completion methods 'make it exhaustive') and Section 3 (completion rules in the mixed framework, Definition 2); Section 6 (experiments use [Greedy, MES, Greedy])

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem mixed_rule_with_exhaustive_completion_is_exhaustive {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rs : List (VotingRule n P)) (R : VotingRule n P)
    (bs : List ℝ) (B : ℝ) (P₀ Pstar : Finset P) (hR : IsExhaustiveRule R)
    (hexec : IsMixedExecution I (rs ++ [R]) (bs ++ [B]) P₀ Pstar) :
    ExhaustiveAt I B Pstar := by sorry

end MixedPB
