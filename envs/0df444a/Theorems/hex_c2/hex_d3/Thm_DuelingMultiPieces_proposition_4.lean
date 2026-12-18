-- Prove2me | Theorems.hex_c2.hex_d3.Thm_DuelingMultiPieces_proposition_4
-- name    : DuelingMultiPieces.proposition_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:05.377276+00:00
-- url     : https://prove2.me/theorems/c2d304eb-91c6-5aa9-966a-124c4dace6a9
-- title:
--   Proposition 4 — 2 cuts, public rate: O(T^{(2+α)/3} log^{2/3} T)
-- statement:
--   Let $k=2$, $\alpha\in(-1/2,1)$ and $0<\delta\le\Delta$. Alice has a deterministic strategy (depending on $\alpha$) and there is a constant $C$ such that for every $c>0$ there is $T_0$ with: for every $T\ge T_0$, all $v_A,v_B\in V(\delta,\Delta)$ and every Bob strategy whose regret on the played history is at most $cT^\alpha$, Alice's regret is at most $C\,T^{(2+\alpha)/3}\log^{2/3}T$.
--
--   Differences from the source:
--   - reading: 'parameterized by α but independent of c' → α fixed first, then Alice's strategy and C, then ∀ c > 0 ∃ T₀; reason: quantifier order expressing the phrase; c is private to Bob, so only the threshold may depend on c
--   - reading: 'Bob's strategy guarantees his regret over horizon T is at most cT^α' (resp. c·f(T)) → hypothesis Reg_B ≤ c·T^α (resp. c·f(T)) on the history the pair plays at horizon T; reason: p. 4 defines 'ensures regret at most γ' on all T-round histories consistent with the pair; for pure strategies that is the one played history, and play at horizon T depends only on the strategies at T
--   - reading: O(·) bound, strategy using the model constants → ∃ Alice strategy SA (a function of her density and the horizon) and constants C, T₀ chosen after δ, Δ only (and after α in Props 4, 6), for all T ≥ T₀ and all v_A, v_B ∈ V(δ,Δ); reason: standard reading of O(·); δ, Δ are constants of the model known to Alice (p. 2); Alice never sees v_B
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 4, p. 15

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 4** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 4, p. 15; proof p. 40). Let `k = 2`. Suppose Bob's strategy
guarantees his regret over time horizon `T` is at most `cT^α`, for `α ∈ (−1/2, 1)` and `c > 0`.
There exists a deterministic strategy for Alice, parameterized by `α` but independent of `c`, that
guarantees her regret is `O(T^{(2+α)/3} log^{2/3} T)`.

**Formalization Note.** "Bob's strategy guarantees his regret over horizon `T` is at most `cT^α`" is the hypothesis
`Reg_B ≤ c·T^α` on the history the pair plays at horizon `T`. "Parameterized by α but independent
of c" is the quantifier order: `α` is fixed first, then Alice's strategy and `C`, then `c`, and only
the threshold `T₀` depends on `c`. `O(·)` is read with explicit constants: Alice's strategy and the constant `C` may depend on the
model constants `δ, Δ` (which Alice knows) but on nothing else; `T₀` is the threshold of the
asymptotic bound. Alice's strategy is a function of her own density (`SA vA`) and the horizon, never
of Bob's density. Both densities lie in `V(δ,Δ)`. -/
theorem proposition_4 (δ Δ : ℝ) (hδ : 0 < δ) (hδΔ : δ ≤ Δ) (α : ℝ) (hα : α ∈ Ioo (-1 / 2 : ℝ) 1) :
    ∃ SA : (ℝ → ℝ) → AliceStrategy (kCutGame 2), ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T → ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
        ∀ SB : BobStrategy (kCutGame 2),
          regB (kCutGame 2) vB (SA vA) SB T ≤ c * (T : ℝ) ^ α →
            regA (kCutGame 2) vA vB (SA vA) SB T ≤
              C * (T : ℝ) ^ ((2 + α) / 3) * Real.log (T : ℝ) ^ ((2 : ℝ) / 3) := by sorry

end DuelingMultiPieces
