-- Prove2me | Theorems.hex_b7.hex_22.Thm_MixedPB_value_greedy_selected_values_nonincreasing
-- name    : MixedPB.value_greedy_selected_values_nonincreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:26:17.658856+00:00
-- url     : https://prove2.me/theorems/b722ee4a-1ad2-5e71-94e1-6d2b023401aa
-- title:
--   Greedy with general satisfaction selects in nonincreasing value for money
-- statement:
--   For a general additive satisfaction function $\mu$ (Section 7.2), Greedy selects projects in nonincreasing order of value for money
--   $$
--   v(p)=\frac{|N_p|\,\mu(p)}{c(p)}.
--   $$
--
--   Greedy with general satisfaction starts from a selected set $S$ and repeatedly adds an affordable project (one with $p\notin S$ and $c(S)+c(p)\le B$) of maximum value $v(p)$. Ties are broken arbitrarily. It stops when no project is affordable. Suppose it selects $p$ at $S$ and the run continues from $S\cup\{p\}$ to the outcome $T$. Then
--   1. $p\in T$, and
--   2. every project $q\in T\setminus(S\cup\{p\})$ selected later satisfies $v(q)\le v(p)$.
--
--   Applied at every step, this shows that the sequence of values of the projects, in the order Greedy selects them, is nonincreasing. With cost satisfaction ($\mu=c$), $v(p)=|N_p|$, and this recovers the corresponding statement for the standard Greedy rule.
--
--   **Formalization Note** The run is `ValueGreedyRun I μ B` and the value is `projectValue I μ`. No sign assumption on $\mu$ is needed.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (General Satisfaction Functions: Greedy sequentially selects the affordable project with highest value for money v(p) = |N_p| mu(p) / c(p)).

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem value_greedy_selected_values_nonincreasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B : ℝ) (S T : Finset P) (p : P)
    (haff : AffordableAt I B S p)
    (hmax : ∀ q, AffordableAt I B S q → projectValue I μ q ≤ projectValue I μ p)
    (hrun : ValueGreedyRun I μ B (insert p S) T) :
    p ∈ T ∧ ∀ q ∈ T \ insert p S, projectValue I μ q ≤ projectValue I μ p := by sorry

end MixedPB
