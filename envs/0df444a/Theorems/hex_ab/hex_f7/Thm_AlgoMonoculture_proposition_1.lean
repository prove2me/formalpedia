-- Prove2me | Theorems.hex_ab.hex_f7.Thm_AlgoMonoculture_proposition_1
-- name    : AlgoMonoculture.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:53.59049+00:00
-- url     : https://prove2.me/theorems/abf759ab-8163-5584-afa3-a80428c37a4f
-- title:
--   Proposition 1 — the uniform profile is the unique neutral strategy profile, is anonymous, and is a Nash equilibrium of both games
-- statement:
--   Let the common action set $A$ have $n>1$ elements, and let $u$ be the uniform distribution on $A$. Then:
--
--   1. $u$ is a mixed strategy, and the profile $(u,u)$ is neutral;
--   2. every neutral strategy profile $(\sigma_1,\sigma_2)$ of mixed strategies equals $(u,u)$;
--   3. $(u,u)$ is anonymous;
--   4. $(u,u)$ is a mixed Nash equilibrium of the coordination game;
--   5. $(u,u)$ is a mixed Nash equilibrium of the coordinated divergence game.
--
--   Differences from the source:
--   - encoding: actions A = {a_1, …, a_n} with n > 1, common to both players (A₁ = A₂ = A) → a finite type A with decidable equality and 1 < Fintype.card A; reason: every n-element label set is such a type and conversely; n is Fintype.card A (cast to ℝ where it appears in a payoff)
--   - encoding: a strategy is a distribution over actions → a vector σ : A → ℝ with σ ∈ stdSimplex ℝ A (σ ≥ 0, Σ σ = 1); reason: probability distributions on a finite set are exactly these vectors
--   - encoding: players 1 and 2; expected payoff under independent draws → Player.one / Player.two; expectedPayoff G i σ₁ σ₂ = Σ_a Σ_b σ₁(a) σ₂(b) u_i(a, b) (player 1 plays a); reason: the mixed extension of a two-player game is this bimatrix expectation; same values
--   - reading: a neutral strategy profile (Definition 1: independent of the relabeling of actions) → IsNeutralProfile σ₁ σ₂: σ₁(π a) = σ₁ a and σ₂(π a) = σ₂ a for every permutation π of A and every a; reason: a relabeling of the common labels acts on both players' strategies at once; the source applies neutrality to strategies
--   - reading: anonymous (independent of player labels) → IsAnonymous σ₁ σ₂ := σ₁ = σ₂; reason: swapping the player labels maps (σ₁, σ₂) to (σ₂, σ₁)
--   - reading: forms a Nash equilibrium (in coordination and coordinated divergence games) → a mixed Nash equilibrium with deviations to every mixed strategy, stated for both games; reason: the sentence applies to both games named in its first half
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Proposition 1, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame
import Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
import Definitions.hex_0c.hex_45.Def_AlgoMonoculture_Strategies

namespace AlgoMonoculture

open TwoPlayerGame

/-- Proposition 1 (arXiv:2604.09502v3, p. 8, PDF 9): with `n = |A| > 1` actions, the profile in
which both players use the uniform distribution over `A` is a neutral strategy profile; every
neutral strategy profile equals it; it is anonymous; and it is a mixed Nash equilibrium of the
coordination game and of the coordinated divergence game. -/
theorem proposition_1 {A : Type*} [Fintype A] [DecidableEq A] (hn : 1 < Fintype.card A) :
    (uniform A ∈ stdSimplex ℝ A ∧ IsNeutralProfile (uniform A) (uniform A)) ∧
    (∀ σ₁ ∈ stdSimplex ℝ A, ∀ σ₂ ∈ stdSimplex ℝ A, IsNeutralProfile σ₁ σ₂ →
      σ₁ = uniform A ∧ σ₂ = uniform A) ∧
    IsAnonymous (uniform A) (uniform A) ∧
    (coordinationGame A).IsMixedNash (uniform A) (uniform A) ∧
    (divergenceGame A).IsMixedNash (uniform A) (uniform A) := by sorry

end AlgoMonoculture
