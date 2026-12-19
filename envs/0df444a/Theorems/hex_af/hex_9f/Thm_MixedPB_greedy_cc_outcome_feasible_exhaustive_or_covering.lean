-- Prove2me | Theorems.hex_af.hex_9f.Thm_MixedPB_greedy_cc_outcome_feasible_exhaustive_or_covering
-- name    : MixedPB.greedy_cc_outcome_feasible_exhaustive_or_covering
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:24:26.428229+00:00
-- url     : https://prove2.me/theorems/af9ff34d-dc19-5ab1-97c3-f5ce8f573152
-- title:
--   GreedyCC outcomes: feasible, and exhaustive or covering
-- statement:
--   Basic properties of Greedy Chamberlin–Courant outcomes.
--
--   Let $P^*$ be an outcome of GreedyCC started at the pre-selected set $P_0$ with budget $B$. Then:
--
--   1. $P_0 \subseteq P^*$: GreedyCC only adds projects;
--   2. if $c(P_0) \le B$ then $c(P^*) \le B$: GreedyCC respects its rule budget;
--   3. either $P^*$ is exhaustive at $B$ (no further project fits), or every voter approves at least one project of $P^*$ (full coverage).
--
--   Items 1 and 2 show that GreedyCC is a voting rule in the sense of the paper's mixed-rule framework: it retains the pre-selected projects and respects its rule budget. Item 3 records its stopping condition, under which it stops only when nothing is affordable or every voter is represented. This is why the paper suggests evaluating mixed rules containing GreedyCC by coverage rather than by EJR+.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Greedy Chamberlin-Courant' (stopping rule) and Section 6.4 (coverage as evaluation measure); Definition 1 (voting rules)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

namespace MixedPB

theorem greedy_cc_outcome_feasible_exhaustive_or_covering {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ Pstar : Finset P)
    (h : IsGreedyCCOutcome I B P₀ Pstar) :
    P₀ ⊆ Pstar ∧ (costSet I P₀ ≤ B → costSet I Pstar ≤ B) ∧
      (ExhaustiveAt I B Pstar ∨ ∀ i, (I.approvals i ∩ Pstar).Nonempty) := by sorry

end MixedPB
