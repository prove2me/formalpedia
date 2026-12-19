-- Prove2me | Theorems.hex_d4.hex_fb.Thm_MixedPB_value_greedy_run_properties
-- name    : MixedPB.value_greedy_run_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:14:09.730487+00:00
-- url     : https://prove2.me/theorems/d4fb953b-18c1-508b-854d-b9ca7c4c9855
-- title:
--   Value-Greedy runs: containment, feasibility, exhaustiveness
-- statement:
--   These are the basic run properties of Value-Greedy, the Greedy rule for a general satisfaction function from Section 7.2.
--
--   Let $\mu$ be a satisfaction function and $B$ a budget. Value-Greedy starts from a set $S$ of pre-selected projects. It repeatedly adds an affordable project of maximum value for money
--   $$
--   v(p)=\frac{|N_p|\,\mu(p)}{c(p)},
--   $$
--   and it stops when no project is affordable. Suppose a run of Value-Greedy from $S$ ends with $T$. Then:
--   1. $S\subseteq T$: pre-selected projects are kept.
--   2. If $c(S)\le B$, then $c(T)\le B$: a feasible start yields a feasible outcome.
--   3. $T$ is exhaustive: every project $p\notin T$ satisfies $c(T)+c(p)>B$.
--   4. If $S$ is already exhaustive, then $T=S$: the rule makes no change to an exhaustive set.
--
--   Mixed rules use these facts when Value-Greedy completes an outcome produced in an earlier stage (Section 7.2). They mirror the corresponding properties of standard Greedy.
--
--   **Formalization Note** The statement holds for every tie-breaking: it quantifies over all runs `ValueGreedyRun I μ B S T`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (General Satisfaction Functions: Greedy by value for money).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem value_greedy_run_properties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B : ℝ) (S T : Finset P)
    (h : ValueGreedyRun I μ B S T) :
    S ⊆ T ∧ (costSet I S ≤ B → costSet I T ≤ B) ∧ ExhaustiveAt I B T ∧
      (ExhaustiveAt I B S → T = S) := by sorry

end MixedPB
