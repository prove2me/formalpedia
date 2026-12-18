-- Prove2me | Theorems.hex_a9.hex_95.Thm_DuelingMultiPieces_proposition_8
-- name    : DuelingMultiPieces.proposition_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:29.672672+00:00
-- url     : https://prove2.me/theorems/a995da8d-a1af-56cf-81ae-a056c9cfb1b1
-- title:
--   Proposition 8 — k ≥ 3 cuts, private rate: O(T k^{3/4}/log T)
-- statement:
--   Let $0<\delta\le\Delta$. There are a constant $C$ and, for each $k$, a deterministic Alice strategy such that for every $\alpha<1$ and $c>0$ there is $T_0$ with: for every $k\ge3$, $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every Bob strategy whose regret on the played history is at most $cT^\alpha$, Alice's regret in the k-cut game is at most $C\,T\,k^{3/4}/\log T$.
--
--   Differences from the source:
--   - reading: 'independent of both α and c' → Alice's strategy and C first, then ∀ α < 1, ∀ c > 0, ∃ T₀; reason: quantifier order expressing the phrase; only the threshold depends on α, c
--   - reading: 'Bob's strategy guarantees his regret over horizon T is at most cT^α' (resp. c·f(T)) → hypothesis Reg_B ≤ c·T^α (resp. c·f(T)) on the history the pair plays at horizon T; reason: p. 4 defines 'ensures regret at most γ' on all T-round histories consistent with the pair; for pure strategies that is the one played history, and play at horizon T depends only on the strategies at T
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - reading: O(·) with the k-dependence written in the bound (k ≥ 3) → C and T₀ chosen before k; Alice's strategy may use k; reason: the k-factor is part of the claim and may not be absorbed into the constant (p. 4: 'O(√(Tk) log(Tk))')
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 8, p. 17

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 8** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 8, p. 17; proof p. 43). Let `k ≥ 3`. Suppose Bob's strategy
guarantees his regret over horizon `T` is at most `cT^α`, for `α ∈ (−∞, 1)` and `c > 0`. There
exists a deterministic strategy for Alice, independent of both `α` and `c`, that guarantees her
regret is `O(T k^{3/4} / log T)`.

**Formalization Note.** "Bob's strategy guarantees his regret over horizon `T` is at most `cT^α`" is the hypothesis
`Reg_B ≤ c·T^α` on the history the pair plays at horizon `T`. "Independent of both α and c" is the
quantifier order: Alice's strategy and `C` come first, then `α < 1` and `c > 0`, and only the
threshold `T₀` depends on `α` and `c`. `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. `C` and `T₀` are chosen before `k ≥ 3`. -/
theorem proposition_8 (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) :
    ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ α : ℝ, α < 1 → ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * (T : ℝ) ^ α →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤
                C * (T : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) / Real.log (T : ℝ) := by sorry

end DuelingMultiPieces
