-- Prove2me | Theorems.hex_55.hex_50.Thm_DuelingMultiPieces_proposition_2
-- name    : DuelingMultiPieces.proposition_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:54.045774+00:00
-- url     : https://prove2.me/theorems/5550c5cc-fe98-5466-8ef0-475d9c793f21
-- title:
--   Proposition 2 — O(√(Tk) log(Tk)) regret for k ≥ 3 cuts against a myopic Bob
-- statement:
--   Let $0<\delta\le\Delta$. There are constants $C$, $T_0$ and, for each $k$, a deterministic Alice strategy such that for every $k\ge3$, every $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every myopic Bob strategy for $v_B$, Alice's Stackelberg regret in the k-cut game is at most $C\sqrt{Tk}\,\log(Tk)$.
--
--   Differences from the source:
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - reading: O(·) with the k-dependence written in the bound (k ≥ 3) → C and T₀ chosen before k; Alice's strategy may use k; reason: the k-factor is part of the claim and may not be absorbed into the constant (p. 4: 'O(√(Tk) log(Tk))')
--   - reading: Bob is myopic (tie-breaking unspecified) → the bound holds against every myopic Bob strategy (IsMyopic: Bob always takes a weakly preferred bin); reason: p. 4 leaves ties open; the proofs shift the final cuts so Bob strictly prefers his piece, so no tie rule is used
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 2, p. 12

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 2** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 2, p. 12). Let `k ≥ 3` and suppose Bob is myopic. Then
Alice has a deterministic strategy which guarantees her Stackelberg regret is `O(√(Tk) log(Tk))`.

**Formalization Note.** `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. The dependence on `k` is part of the claim: `C` and `T₀` are
chosen before `k` (Alice's strategy `SA k` may use `k`). The bound holds against every myopic Bob. -/
theorem proposition_2 (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    ∃ C : ℝ, ∃ T₀ : ℕ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB →
            regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * Real.sqrt ((T : ℝ) * k) * Real.log ((T : ℝ) * k) := by sorry

end DuelingMultiPieces
