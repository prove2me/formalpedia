-- Prove2me | Theorems.hex_9e.hex_59.Thm_DuelingMultiPieces_theorem_1
-- name    : DuelingMultiPieces.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:04.882291+00:00
-- url     : https://prove2.me/theorems/9e59530c-425f-5775-b744-0559140e9a08
-- title:
--   Theorem 1 — Ω(T/(log T)²) regret in the measurable-cut game against a myopic Bob
-- statement:
--   In the measurable-cut game there are absolute constants $C>0$ and $T_0\in\mathbb N$ such that for all $0<\delta\le\Delta$, every Alice density $v_A\in V(\delta,\Delta)$ and every deterministic Alice strategy $S_A$, there is a single Bob density $v_B$ (values in $[2\delta/3,2\Delta]$, $\int_0^1v_B=1$), not depending on the horizon, such that for every horizon $T\ge T_0$ and every myopic Bob strategy for $v_B$, Alice's Stackelberg regret against $u^*_A(\infty)$ is at least $C\,T/(\log T)^2$.
--
--   Differences from the source:
--   - reading: Ω(T/(log T)²) for T ≥ T₀ ('There exists T₀ … for every valuation and deterministic strategy of Alice') → ∃ C > 0, T₀ chosen before δ, Δ, v_A, S_A; reason: the proof's per-round regret log(20/19)/(4(log(10T)+2)²) and Lemma 3's n₀ are absolute (pp. 28–29)
--   - reading: 'there exists a Bob valuation' (model class V, constants δ, Δ unspecified: 'there exist constants Δ ≥ δ > 0', p. 2) → Bob's density is normalized with values in [2δ/3, 2Δ] on [0,1]; reason: the lower-bound Bobs are built for a uniform Alice and transported by Lemma 1, eq. (15), p. 23: the uniform-Alice Bob densities take values in [2/3, 2] (p. 24); requiring v_B ∈ V(δ,Δ) would make the claim false for δ = Δ = 1 (V = {uniform}, Alice knows Bob)
--   - reading: Bob is myopic (tie-breaking unspecified) → the bound holds against every myopic Bob strategy (IsMyopic: Bob always takes a weakly preferred bin); reason: p. 4 leaves ties open; the proof (pp. 24–29) lists every partition Alice's strategy can make under every one of the at most 2^h feedback sequences of an h-round game, so it covers every tie rule
--   - encoding: two Lebesgue-measurable pieces partitioning [0,1] → a NullMeasurableSet S (Lebesgue measure), pieces S ∩ [0,1] and [0,1] \ S; reason: Lean convention; null-measurable sets are exactly the Lebesgue-measurable sets
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 1, p. 4

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Theorem 1** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 1, p. 4; restated pp. 9, 23). In the measurable-cut game with a
myopic Bob there is `T₀ ∈ ℕ` such that for every valuation and deterministic strategy of Alice
there is a Bob valuation against which Alice's regret is `Ω(T/(log T)²)` for every horizon
`T ≥ T₀`.

**Formalization Note.** `Ω(·)` is an explicit constant `C > 0`; `C` and `T₀` are chosen before
`δ, Δ`, Alice's density and strategy (the proof's per-round regret
`log(20/19)/(4(log(10T)+2)²)` and Lemma 3's `n₀` are absolute). Bob's density `vB` is chosen once,
before the horizon `T` (p. 9: "Bob's valuation is independent of T"), and the bound holds against
every myopic Bob strategy for `vB` (any tie-breaking). Bob's density lies in the class that the
Lemma 1 transport produces from the uniform-Alice construction (values `2/3 … 2`, eq. (15),
p. 23): `2δ/3 ≤ vB ≤ 2Δ`, `∫₀¹ vB = 1`. The regret is measured against `u*_A(∞)`. -/
theorem theorem_1 :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∀ vA : ℝ → ℝ, IsDensity δ Δ vA → ∀ SA : AliceStrategy measCutGame,
        ∃ vB : ℝ → ℝ, IsDensity (2 * δ / 3) (2 * Δ) vB ∧
          ∀ T : ℕ, T₀ ≤ T → ∀ SB : BobStrategy measCutGame, IsMyopic measCutGame vB SB →
            C * (T : ℝ) / Real.log (T : ℝ) ^ 2 ≤ regA measCutGame vA vB SA SB T := by sorry

end DuelingMultiPieces
