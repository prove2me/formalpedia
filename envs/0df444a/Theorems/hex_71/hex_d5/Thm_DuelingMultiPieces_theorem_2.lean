-- Prove2me | Theorems.hex_71.hex_d5.Thm_DuelingMultiPieces_theorem_2
-- name    : DuelingMultiPieces.theorem_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:57.014555+00:00
-- url     : https://prove2.me/theorems/71d59e42-8119-5462-bdc4-e2ebbdc9ff56
-- title:
--   Theorem 2 — k ≥ 2 cuts, myopic Bob: O(√(Tk) log(Tk)) upper and Ω(√T/k^{3/2}) lower bound
-- statement:
--   **Upper bound.** For all $0<\delta\le\Delta$ there are constants $C$, $T_0$ and, for each $k$, a deterministic Alice strategy such that for every $k\ge2$, $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every myopic Bob strategy, Alice's regret in the k-cut game is at most $C\sqrt{Tk}\log(Tk)$.
--
--   **Lower bound.** There are $c>0$ and $T_0$ such that for every $k\ge2$, every horizon $T\ge T_0$, all $0<\delta\le\Delta$, every Alice density $v_A\in V(\delta,\Delta)$ and every deterministic Alice strategy in the k-cut game, there are a Bob density $v_B$ (values in $[\delta/2,2\Delta]$, normalized) and a myopic Bob strategy for $v_B$ against which Alice's Stackelberg regret is at least $c\sqrt T/k^{3/2}$.
--
--   Differences from the source:
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - reading: O(·) with the k-dependence written in the bound (k ≥ 2) → C and T₀ chosen before k; Alice's strategy may use k; reason: the k-factor is part of the claim and may not be absorbed into the constant (p. 4: 'O(√(Tk) log(Tk))')
--   - reading: Bob is myopic (tie-breaking unspecified) → the bound holds against every myopic Bob strategy (IsMyopic: Bob always takes a weakly preferred bin); reason: p. 4 leaves ties open; the proofs shift the final cuts so Bob strictly prefers his piece, so no tie rule is used
--   - reading: Ω(·) bound → ∃ c > 0 and T₀ chosen before k, δ, Δ, v_A and S_A; reason: the proofs' constants are absolute (Lemma 9, Lemma 13 and the choice of w); uniformity in k is part of the claim
--   - reading: 'there exists a Bob valuation' (model class V, constants δ, Δ unspecified: 'there exist constants Δ ≥ δ > 0', p. 2) → Bob's density is normalized with values in [δ/2, 2Δ] on [0,1]; reason: the lower-bound Bobs are built for a uniform Alice and transported by Lemma 1, eq. (15), p. 23: the spiked densities σ^k take values in [1/2, 2] (Lemma 8, p. 44); requiring v_B ∈ V(δ,Δ) would make the claim false for δ = Δ = 1 (V = {uniform}, Alice knows Bob)
--   - reading: Bob is myopic (tie-breaking unspecified) → ∃ a myopic strategy for v_B (a fixed tie rule) achieving the bound; reason: the proof simulates Alice against a fixed σ^k_0-Bob, which needs a fixed tie rule (p. 49)
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 2, p. 4

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Theorem 2** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 2, p. 4). Let `k ≥ 2`. Suppose Bob is myopic. There exists a
deterministic strategy for Alice that guarantees her regret over horizon `T` is `O(√(Tk) log(Tk))`.
Moreover, for every Alice valuation and deterministic Alice strategy, there exists a Bob valuation
against which her regret is `Ω(√T / k^{3/2})`.

**Formalization Note.** Upper clause: `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. `C` and `T₀` are chosen before `k ≥ 2`; the bound
holds against every myopic Bob. Lower clause (Proposition 3): `Ω(·)` is an explicit constant `c > 0`, chosen with the threshold `T₀` before `k`, the horizon,
`δ, Δ`, Alice's density and strategy. Bob's density may depend on the horizon `T` and on Alice's
strategy; it lies in the class the Lemma 1 transport produces from the spiked densities `σ^k`
(values in `[1/2, 2]`, Lemma 8, p. 44; eq. (15), p. 23): `δ/2 ≤ vB ≤ 2Δ`, `∫₀¹ vB = 1`. Bob is a myopic strategy
for `vB` exhibited by the statement. -/
theorem theorem_2 :
    (∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∃ C : ℝ, ∃ T₀ : ℕ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB →
            regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * Real.sqrt ((T : ℝ) * k) * Real.log ((T : ℝ) * k)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧
            ∃ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB ∧
              c * Real.sqrt (T : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ regA (kCutGame k) vA vB SA SB T) := by sorry

end DuelingMultiPieces
