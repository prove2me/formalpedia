-- Prove2me | Theorems.hex_56.hex_21.Thm_MixedPB_standard_greedy_run_has_early_stopping_prefix
-- name    : MixedPB.standard_greedy_run_has_early_stopping_prefix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:48.205975+00:00
-- url     : https://prove2.me/theorems/56215777-afca-5468-8b9c-4c5618ac563b
-- title:
--   Standard Greedy runs start with an early-stopping run
-- statement:
--   Every run of standard Greedy begins with a run of Greedy with early stopping at the same budget.
--
--   Let $I$ be a participatory budgeting instance, $B$ a budget and $P_0$ a pre-selected set. If $T$ is a possible outcome of standard Greedy started at $P_0$ with budget $B$, then there is a set $E$ with
--   $$
--   E \in \mathrm{Greedy}^{\mathrm{ES}}(B, P_0), \qquad P_0 \subseteq E \subseteq T, \qquad T \in \mathrm{Greedy}(B, E).
--   $$
--   So standard Greedy can be viewed as early-stopping Greedy followed by a standard Greedy completion with the same budget. The early-stopping phase selects projects in decreasing order of support. The paper's Theorem 3 analysis exploits exactly this monotone phase, since every pre-selected project has at least as many supporters as every unselected one. The completion phase is what can select a project with fewer supporters after skipping an unaffordable, well-supported one.
--
--   This is the special case $B_1 = B_2$ of `MixedPB.mixing_early_stopping_greedy_with_greedy_is_greedy`, together with the fact that Greedy runs only add projects.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 3 (Greedy and Greedy with early stopping, PDF p. 6) and Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem standard_greedy_run_has_early_stopping_prefix {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ T : Finset P)
    (h : IsGreedyOutcome I .standard B P₀ T) :
    ∃ E, IsGreedyOutcome I .earlyStopping B P₀ E ∧ P₀ ⊆ E ∧ E ⊆ T ∧
      IsGreedyOutcome I .standard B E T := by sorry

end MixedPB
