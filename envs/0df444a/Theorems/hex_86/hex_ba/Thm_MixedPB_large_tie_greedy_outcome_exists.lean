-- Prove2me | Theorems.hex_86.hex_ba.Thm_MixedPB_large_tie_greedy_outcome_exists
-- name    : MixedPB.large_tie_greedy_outcome_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:24:14.137697+00:00
-- url     : https://prove2.me/theorems/86ba3ae9-caed-521d-8185-a319490bdead
-- title:
--   Greedy with large-project tie-breaking: existence and refinement
-- statement:
--   **Greedy with tie-breaking in favor of large projects is well defined and is a special case of Greedy.**
--
--   Let $I$ be a participatory budgeting instance, $B_{\mathrm G}$ a Greedy budget and $P_0$ a set of pre-selected projects. Consider the standard Greedy rule that, among the affordable projects of maximum support, always selects one of maximum cost. Then:
--
--   1. an outcome of $\mathrm{Greedy}(B_{\mathrm G},P_0)$ with large-project tie-breaking exists;
--   2. every such outcome is an outcome of the standard Greedy rule $\mathrm{Greedy}(B_{\mathrm G},P_0)$ under some tie-breaking.
--
--   The counterexamples of Theorem 4 and Propositions 7–8 use "Greedy (both tie-breaking in favor of large projects)". This result ensures that this tie-breaking is always realizable and that it is one admissible tie-breaking of standard Greedy, so all results about standard Greedy outcomes (for example Proposition 2) apply to it.
--
--   **Formalization Note** Large-tie runs are `LargeTieGreedyRun`, whose steps require `LargeProjectTie`: maximum support among affordable projects, then maximum cost among those.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Theorem 4 (PDF p. 12: 'both tie-breaking in favor of large projects') and Greedy definition (Section 2, PDF p. 3: arbitrary tie-breaking)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem large_tie_greedy_outcome_exists {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    (∃ Pstar, IsLargeTieGreedyOutcome I B_G P₀ Pstar) ∧
    ∀ Pstar, IsLargeTieGreedyOutcome I B_G P₀ Pstar → IsGreedyOutcome I .standard B_G P₀ Pstar := by sorry

end MixedPB
