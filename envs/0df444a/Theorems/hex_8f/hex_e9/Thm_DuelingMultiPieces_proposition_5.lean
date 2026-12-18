-- Prove2me | Theorems.hex_8f.hex_e9.Thm_DuelingMultiPieces_proposition_5
-- name    : DuelingMultiPieces.proposition_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:57.032247+00:00
-- url     : https://prove2.me/theorems/8fe94f41-995d-5e04-8d1e-b9c8db94de4e
-- title:
--   Proposition 5 — k ≥ 2 cuts, public rate: Ω(T^{(2+α)/3}/k) with an O(T^α)-regret Bob
-- statement:
--   Let $\alpha\in(-1/2,1)$. There are $c>0$, $C'>0$ and $T_0$ such that for every $k\ge2$, every $T\ge T_0$, all $0<\delta\le\Delta$, every $v_A\in V(\delta,\Delta)$ and every Alice strategy in the k-cut game, there are a Bob density $v_B$ (values in $[\delta/2,2\Delta]$, normalized) and a Bob strategy whose regret on the played history is at most $C'T^\alpha$ while Alice's regret is at least $c\,T^{(2+\alpha)/3}/k$.
--
--   Differences from the source:
--   - reading: Ω(·) bound → ∃ c > 0 and T₀ chosen before k, δ, Δ, v_A and S_A; reason: the proofs' constants are absolute (Lemma 9, Lemma 13 and the choice of w); uniformity in k is part of the claim
--   - reading: 'there exists a Bob valuation' (model class V, constants δ, Δ unspecified: 'there exist constants Δ ≥ δ > 0', p. 2) → Bob's density is normalized with values in [δ/2, 2Δ] on [0,1]; reason: the lower-bound Bobs are built for a uniform Alice and transported by Lemma 1, eq. (15), p. 23: the spiked densities σ^k take values in [1/2, 2] (Lemma 8, p. 44); requiring v_B ∈ V(δ,Δ) would make the claim false for δ = Δ = 1 (V = {uniform}, Alice knows Bob)
--   - reading: an O(T^α)-regret strategy for Bob → a Bob strategy with Reg_B ≤ C'·T^α on the played history, C' > 0 chosen with c and T₀; reason: explicit constant for O(·); the constructed Bob may depend on T and on Alice's strategy (the proof simulates S_A)
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 5, p. 15

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 5** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 5, p. 15; proof pp. 49–50). Let `k ≥ 2`. Suppose Bob's
strategy guarantees his regret over time horizon `T` is at most `cT^α`, for `α ∈ (−1/2, 1)` and
`c > 0`. For every Alice valuation and strategy, there exists a Bob valuation and an
`O(T^α)`-regret strategy for Bob so that Alice incurs `Ω(T^{(2+α)/3} / k)` regret.

**Formalization Note.** `Ω(·)` is an explicit constant `c > 0`, chosen with the threshold `T₀` before `k`, the horizon,
`δ, Δ`, Alice's density and strategy. Bob's density may depend on the horizon `T` and on Alice's
strategy; it lies in the class the Lemma 1 transport produces from the spiked densities `σ^k`
(values in `[1/2, 2]`, Lemma 8, p. 44; eq. (15), p. 23): `δ/2 ≤ vB ≤ 2Δ`, `∫₀¹ vB = 1`. "An `O(T^α)`-regret strategy for Bob" is a Bob strategy with
`Reg_B ≤ C'·T^α` on the played history, for a constant `C'` chosen with `c` and `T₀`. Alice's strategies are the pure strategies of the model (p. 9). -/
theorem proposition_5 (α : ℝ) (hα : α ∈ Ioo (-1 / 2 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k →
      ∀ T : ℕ, T₀ ≤ T → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ α ∧
              c * (T : ℝ) ^ ((2 + α) / 3) / (k : ℝ) ≤ regA (kCutGame k) vA vB SA SB T := by sorry

end DuelingMultiPieces
