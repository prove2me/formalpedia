-- Prove2me | Theorems.hex_92.hex_ae.Thm_AlgoMonoculture_remark_pure_nash_equilibria
-- name    : AlgoMonoculture.remark_pure_nash_equilibria
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:40.842691+00:00
-- url     : https://prove2.me/theorems/92ae2067-4cb2-5fc2-b159-16eefe942e3e
-- title:
--   Section 2 remark — the coordination game has n pure Nash equilibria, the coordinated divergence game n(n−1), and players are indifferent among them
-- statement:
--   Let the common action set $A$ have $n>1$ elements. Then:
--
--   1. the coordination game has exactly $n$ pure Nash equilibria;
--   2. the coordinated divergence game has exactly $n(n-1)$ pure Nash equilibria;
--   3. in each game the players are indifferent among all of its pure Nash equilibria: for any two pure Nash equilibria $(a,b)$ and $(a',b')$ of the same game and each player $i$, $u_i(a,b)=u_i(a',b')$.
--
--   Differences from the source:
--   - encoding: actions A = {a_1, …, a_n} with n > 1, common to both players (A₁ = A₂ = A) → a finite type A with decidable equality and 1 < Fintype.card A; reason: every n-element label set is such a type and conversely; n is Fintype.card A (cast to ℝ where it appears in a payoff)
--   - encoding: the number of pure Nash equilibria → Set.ncard of the set of action pairs (a, b) ∈ A × A that are pure Nash equilibria; n(n−1) as the natural number card A * (card A − 1); reason: A × A is finite, so ncard is its cardinality; 1 < card A, so the truncated subtraction is exact
--   - reading: players are indifferent among all these equilibria → for any two pure Nash equilibria of the same game and each player i, u_i takes the same value at both; reason: indifference among outcomes means equal payoffs for each player
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Section 2, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames

namespace AlgoMonoculture

open TwoPlayerGame

/-- Section 2 remark (arXiv:2604.09502v3, p. 7, PDF 8): with `n = |A| > 1` actions, the
coordination game has exactly `n` pure Nash equilibria and the coordinated divergence game exactly
`n(n − 1)`; in each game every player gets the same payoff at all of its pure Nash equilibria. -/
theorem remark_pure_nash_equilibria {A : Type*} [Fintype A] [DecidableEq A]
    (hn : 1 < Fintype.card A) :
    {p : A × A | (coordinationGame A).IsPureNash p.1 p.2}.ncard = Fintype.card A ∧
    {p : A × A | (divergenceGame A).IsPureNash p.1 p.2}.ncard =
      Fintype.card A * (Fintype.card A - 1) ∧
    (∀ p q : A × A, (coordinationGame A).IsPureNash p.1 p.2 →
      (coordinationGame A).IsPureNash q.1 q.2 → ∀ i : Player,
        (coordinationGame A).u i p.1 p.2 = (coordinationGame A).u i q.1 q.2) ∧
    (∀ p q : A × A, (divergenceGame A).IsPureNash p.1 p.2 →
      (divergenceGame A).IsPureNash q.1 q.2 → ∀ i : Player,
        (divergenceGame A).u i p.1 p.2 = (divergenceGame A).u i q.1 q.2) := by sorry

end AlgoMonoculture
