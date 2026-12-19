-- Prove2me | Theorems.hex_69.hex_f6.Thm_MixedPB_greedy_rule_is_exhaustive_and_completes_mixed_rules
-- name    : MixedPB.greedy_rule_is_exhaustive_and_completes_mixed_rules
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:44:44.591087+00:00
-- url     : https://prove2.me/theorems/69f62bda-c0aa-56c7-8551-f0c9c2514670
-- title:
--   Greedy completion makes mixed rules exhaustive
-- statement:
--   A voting rule implementing standard Greedy is an exhaustive voting rule, and every mixed rule ending with it produces an outcome that is exhaustive at the final rule budget.
--
--   Let $G$ be a voting rule such that, for every instance $I$, rule budget $B$ and input set $S$, the set $G(I, B, S)$ is a possible outcome of standard Greedy started at $S$ with budget $B$ (for some tie-breaking). Then:
--
--   1. $G$ is an exhaustive voting rule. On every admissible input ($0 < B \le B_I$ and $c(S) \le B$) it keeps the pre-selected projects, $S \subseteq G(I, B, S)$, respects its budget, $c(G(I, B, S)) \le B$, and returns a set to which no further project fits within $B$.
--   2. For every mixed execution of $[R_1, \dots, R_{m-1}, G]$ with final rule budget $B_m$, the outcome $P^*$ is exhaustive at $B_m$.
--
--   In particular, the mixed rules $[\mathrm{Greedy}, \mathrm{MES}^{M}, \mathrm{Greedy}]$ with rule budgets $[\alpha_G B, B, B]$ used throughout the paper's experiments (Section 6) always produce exhaustive outcomes. This is the purpose of completing MES with Greedy: "A well-known issue with MES is that it can leave a significant portion of the budget unspent, which is why we complete it with Greedy to guarantee an exhaustive outcome."
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6 (experiments: MES completed by Greedy 'to guarantee an exhaustive outcome'), Section 3 (completion rules), Definition 1

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

namespace MixedPB

theorem greedy_rule_is_exhaustive_and_completes_mixed_rules {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (G : VotingRule n P) (hG : ∀ I B S, IsGreedyOutcome I .standard B S (G I B S)) :
    IsExhaustiveRule G ∧
    ∀ (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (B : ℝ) (P₀ Pstar : Finset P),
      IsMixedExecution I (rs ++ [G]) (bs ++ [B]) P₀ Pstar → ExhaustiveAt I B Pstar := by sorry

end MixedPB
