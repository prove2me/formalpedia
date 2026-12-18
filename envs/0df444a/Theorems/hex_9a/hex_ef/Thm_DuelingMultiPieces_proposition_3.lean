-- Prove2me | Theorems.hex_9a.hex_ef.Thm_DuelingMultiPieces_proposition_3
-- name    : DuelingMultiPieces.proposition_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:12.238965+00:00
-- url     : https://prove2.me/theorems/9aef1a10-9e55-5e3c-8e20-963b19d8755e
-- title:
--   Proposition 3 — Ω(√T/k^{3/2}) regret for k ≥ 2 cuts against a myopic Bob
-- statement:
--   There are $c>0$ and $T_0$ such that for every $k\ge2$, every horizon $T\ge T_0$, all $0<\delta\le\Delta$, every Alice density $v_A\in V(\delta,\Delta)$ and every deterministic Alice strategy in the k-cut game, there are a Bob density $v_B$ (values in $[\delta/2,2\Delta]$, normalized) and a myopic Bob strategy for $v_B$ against which Alice's Stackelberg regret is at least $c\sqrt T/k^{3/2}$.
--
--   Differences from the source:
--   - reading: Ω(·) bound → ∃ c > 0 and T₀ chosen before k, δ, Δ, v_A and S_A; reason: the proofs' constants are absolute (Lemma 9, Lemma 13 and the choice of w); uniformity in k is part of the claim
--   - reading: 'there exists a Bob valuation' (model class V, constants δ, Δ unspecified: 'there exist constants Δ ≥ δ > 0', p. 2) → Bob's density is normalized with values in [δ/2, 2Δ] on [0,1]; reason: the lower-bound Bobs are built for a uniform Alice and transported by Lemma 1, eq. (15), p. 23: the spiked densities σ^k take values in [1/2, 2] (Lemma 8, p. 44); requiring v_B ∈ V(δ,Δ) would make the claim false for δ = Δ = 1 (V = {uniform}, Alice knows Bob)
--   - reading: Bob is myopic (tie-breaking unspecified) → ∃ a myopic strategy for v_B (a fixed tie rule) achieving the bound; reason: the proof simulates Alice against a fixed σ^k_0-Bob, which needs a fixed tie rule (p. 49)
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 3, p. 13

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 3** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 3, p. 13). Let `k ≥ 2`. Suppose Bob is myopic. For every
Alice valuation and deterministic Alice strategy, there exists a Bob valuation against which her
regret is `Ω(√T / k^{3/2})`.

**Formalization Note.** `Ω(·)` is an explicit constant `c > 0`, chosen with the threshold `T₀` before `k`, the horizon,
`δ, Δ`, Alice's density and strategy. Bob's density may depend on the horizon `T` and on Alice's
strategy; it lies in the class the Lemma 1 transport produces from the spiked densities `σ^k`
(values in `[1/2, 2]`, Lemma 8, p. 44; eq. (15), p. 23): `δ/2 ≤ vB ≤ 2Δ`, `∫₀¹ vB = 1`. Bob is a myopic strategy for `vB` that the statement exhibits
(the proof simulates Alice against a fixed `σ^k_0`-Bob, which needs a fixed tie rule). The claim is
for every `T ≥ T₀`, including `T < k` (the printed proof assumes `T ≥ k`). -/
theorem proposition_3 :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧
            ∃ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB ∧
              c * Real.sqrt (T : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ regA (kCutGame k) vA vB SA SB T := by sorry

end DuelingMultiPieces
