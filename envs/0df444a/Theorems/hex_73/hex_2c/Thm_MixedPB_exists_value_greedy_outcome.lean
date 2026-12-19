-- Prove2me | Theorems.hex_73.hex_2c.Thm_MixedPB_exists_value_greedy_outcome
-- name    : MixedPB.exists_value_greedy_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:33:26.816733+00:00
-- url     : https://prove2.me/theorems/732c150e-22e7-53ad-926e-d29f28b819df
-- title:
--   Value-for-money Greedy always has an outcome
-- statement:
--   Value-for-money Greedy is well defined: for every satisfaction function, budget and pre-selected set, it has a terminating run.
--
--   Let $I$ be a participatory budgeting instance, $\mu$ a satisfaction function, $B$ a budget and $P_0$ a set of pre-selected projects. Then there is a set $P^*$ such that value-for-money Greedy (Section 7.2), started at $P_0$ with budget $B$, can end at $P^*$. The rule repeatedly adds an affordable project maximizing $v(p) = |N_p|\mu(p)/c(p)$ until no project is affordable.
--
--   This makes the generalized Greedy rule of Section 7.2 a well-defined constituent of mixed rules for general satisfaction functions. It also makes universally quantified statements about its outcomes non-vacuous.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 'General Satisfaction Functions' (generalized Greedy)

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

namespace MixedPB

theorem exists_value_greedy_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsValueGreedyOutcome I μ B P₀ Pstar := by sorry

end MixedPB
