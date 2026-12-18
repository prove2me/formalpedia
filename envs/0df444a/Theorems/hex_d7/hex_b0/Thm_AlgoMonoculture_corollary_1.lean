-- Prove2me | Theorems.hex_d7.hex_b0.Thm_AlgoMonoculture_corollary_1
-- name    : AlgoMonoculture.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:13.857243+00:00
-- url     : https://prove2.me/theorems/d7b0e5da-b9db-5596-985c-addf70b008fb
-- title:
--   Corollary 1 — the same deterministic algorithm on the same input gets the lowest payoff (0) in coordinated divergence and the highest (1) in coordination
-- statement:
--   Let the common action set $A$ have $n>1$ elements. Suppose two users deploy the same deterministic algorithm $f:M\to A$ on the same input $m\in M$, so that each plays the point mass at $f(m)$. Then for each player $i$:
--
--   1. in the coordinated divergence game, player $i$'s expected payoff is $0$, and this is the lowest possible payoff: it is at most $u_i(\tau_1,\tau_2)$ for every profile $(\tau_1,\tau_2)$ of mixed strategies;
--   2. in the coordination game, player $i$'s expected payoff is $1$, and this is the highest possible payoff: it is at least $u_i(\tau_1,\tau_2)$ for every profile $(\tau_1,\tau_2)$ of mixed strategies.
--
--   Differences from the source:
--   - encoding: actions A = {a_1, …, a_n} with n > 1, common to both players (A₁ = A₂ = A) → a finite type A with decidable equality and 1 < Fintype.card A; reason: every n-element label set is such a type and conversely; n is Fintype.card A (cast to ℝ where it appears in a payoff)
--   - encoding: a strategy is a distribution over actions → a vector σ : A → ℝ with σ ∈ stdSimplex ℝ A (σ ≥ 0, Σ σ = 1); reason: probability distributions on a finite set are exactly these vectors
--   - encoding: players 1 and 2; expected payoff under independent draws → Player.one / Player.two; expectedPayoff G i σ₁ σ₂ = Σ_a Σ_b σ₁(a) σ₂(b) u_i(a, b) (player 1 plays a); reason: the mixed extension of a two-player game is this bimatrix expectation; same values
--   - reading: two users deploy the same algorithm, with the same input, and the algorithm is deterministic (A : M → A) → both players use (AlgorithmicPlayer.ofDeterministic f).dist m, the point mass at f m, for one f : M → A and one m : M; reason: a deterministic algorithm outputs one action; deployed as an algorithmic player it is the point mass at that action
--   - reading: the lowest (highest) possible payoff → at most (at least) player i's expected payoff at every profile of mixed strategies (τ₁, τ₂); reason: 'possible' ranges over every strategy profile of the game
--   - generalization: lowest / highest possible payoff (values not printed) → also states the values: payoff 0 in the coordinated divergence game and 1 in the coordination game; reason: adds the attained values to the extremality clauses, which remain stated in full; specializes to the printed claim by dropping them
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Corollary 1, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_c5.hex_fc.Def_AlgoMonoculture_AlgorithmicPlayer

namespace AlgoMonoculture

open TwoPlayerGame

/-- Corollary 1 (arXiv:2604.09502v3, p. 9, PDF 10): if both players deploy the same deterministic
algorithm `f : M → A` on the same input `m` (each then plays the point mass at `f m`), each player
receives payoff `0` in the coordinated divergence game, the lowest payoff over all mixed strategy
profiles, and payoff `1` in the coordination game, the highest payoff over all mixed strategy
profiles. -/
theorem corollary_1 {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A)
    {M : Type*} (f : M → A) (m : M) (i : Player) :
    ((divergenceGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
        ((AlgorithmicPlayer.ofDeterministic f).dist m) = 0 ∧
      ∀ τ₁ ∈ stdSimplex ℝ A, ∀ τ₂ ∈ stdSimplex ℝ A,
        (divergenceGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
            ((AlgorithmicPlayer.ofDeterministic f).dist m) ≤
          (divergenceGame A).expectedPayoff i τ₁ τ₂) ∧
    ((coordinationGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
        ((AlgorithmicPlayer.ofDeterministic f).dist m) = 1 ∧
      ∀ τ₁ ∈ stdSimplex ℝ A, ∀ τ₂ ∈ stdSimplex ℝ A,
        (coordinationGame A).expectedPayoff i τ₁ τ₂ ≤
          (coordinationGame A).expectedPayoff i ((AlgorithmicPlayer.ofDeterministic f).dist m)
            ((AlgorithmicPlayer.ofDeterministic f).dist m)) := by sorry

end AlgoMonoculture
