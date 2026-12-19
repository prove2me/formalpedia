-- Prove2me | Theorems.hex_48.hex_c2.Thm_MixedPB_exists_greedy_cc_outcome
-- name    : MixedPB.exists_greedy_cc_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:22:18.881853+00:00
-- url     : https://prove2.me/theorems/48c21d8e-55fa-584b-9b65-c5b8f209780f
-- title:
--   GreedyCC always has an outcome
-- statement:
--   Greedy Chamberlin–Courant is well defined: from every pre-selected set and for every budget, it has a terminating run.
--
--   Let $I$ be a participatory budgeting instance, $B$ a budget and $P_0$ a set of pre-selected projects. Then there is a set $P^*$ such that GreedyCC, started at $P_0$ with budget $B$, can end at $P^*$. GreedyCC (Appendix E) repeatedly adds an affordable project maximizing the number of unrepresented supporters per unit cost, and stops when nothing is affordable or every voter is represented.
--
--   This guarantees that the mixed rules $[\mathrm{Greedy}, \mathrm{GreedyCC}, \dots]$ considered in the paper's experiments (Section 6.4) are well defined at every stage. It also makes universally quantified statements about GreedyCC outcomes non-vacuous.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Greedy Chamberlin-Courant'

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

set_option autoImplicit false

namespace MixedPB

theorem exists_greedy_cc_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsGreedyCCOutcome I B P₀ Pstar := by sorry

end MixedPB
