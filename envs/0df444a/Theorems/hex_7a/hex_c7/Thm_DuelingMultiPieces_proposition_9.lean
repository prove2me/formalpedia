-- Prove2me | Theorems.hex_7a.hex_c7.Thm_DuelingMultiPieces_proposition_9
-- name    : DuelingMultiPieces.proposition_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:47:49.716487+00:00
-- url     : https://prove2.me/theorems/7ac78d35-dd00-5d18-acc8-f742ace3a650
-- title:
--   Proposition 9 — k ≥ 2 cuts, private rate: no O(T^β), β < 1, rate-independent strategy
-- statement:
--   Let $k\ge2$, $\beta<1$, $0<\delta\le\Delta$, $v_A\in V(\delta,\Delta)$ and let $S_A$ be a deterministic Alice strategy in the k-cut game. Suppose that for every $\alpha<1$ and $c>0$ there are $C$ and $T_0$ such that for every $T\ge T_0$, every Bob density $v_B$ (values in $[\delta/4,7\Delta/4]$, normalized) and every Bob strategy whose regret on the played history is at most $cT^\alpha$, Alice's regret is at most $CT^\beta$. Then there are a Bob density $v_B$ in the same class (independent of $T$), constants $C'$ and $c''>0$ and a threshold $T_1$ such that for every $T\ge T_1$ some Bob strategy has regret at most $C'T^\beta$ on the played history while Alice's regret is at least $c''T$.
--
--   Differences from the source:
--   - reading: 'against such a Bob' / 'there exists a Bob valuation' (model class V) → Bob densities normalized with values in [δ/4, 7Δ/4], in both the hypothesis and the conclusion; reason: the proof's v¹_B, v²_B take values in [1/4, 7/4] for a uniform Alice (eq. (128), p. 50), transported by Lemma 1, eq. (15)
--   - reading: 'S_A, independent of both α and c, guarantees her regret is O(T^β) against such a Bob' → one S_A fixed before α, c; for all α < 1, c > 0 there are C, T₀ (depending on α, c) with Reg_A ≤ C·T^β for T ≥ T₀ against every Bob with Reg_B ≤ c·T^α; reason: the O-constant of a guarantee against Bobs of rate (α, c) may depend on that rate; the proof fixes C from one myopic Bob
--   - reading: 'a Bob valuation and strategy that guarantees Bob's regret is O(T^β) but ensures Alice's regret is Ω(T)' → one density v_B, constants C', c'' > 0, T₁, and for each T ≥ T₁ a Bob strategy with Reg_B ≤ C'·T^β and Reg_A ≥ c''·T; reason: explicit constants; the proof's Bob2 depends on T (threshold 6cT^β), his density does not
--   - encoding: k cuts and any grouping of the k+1 intervals into two pieces → the alternating partition of a cut vector 0 ≤ x_1 ≤ … ≤ x_k ≤ 1 (kCutGame k); reason: the paper's own convention, without loss of generality (p. 8): fewer cuts by repeating points
--   - encoding: rounds t = 1,…,T and all T-round histories consistent with (S_A, S_B) → rounds t = 0,…,T−1 of the unique history `history G SA SB T` the deterministic pair plays; reason: Lean convention; a pair of pure strategies has exactly one T-round history (p. 9)
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 9, p. 17

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 9** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 9, p. 17; proof pp. 50–51). Let `k ≥ 2`. Suppose Bob's
strategy guarantees his regret over horizon `T` is at most `cT^α`, for `α ∈ (−∞, 1)` and `c > 0`.
Suppose that for some constant `β < 1`, Alice uses a strategy `S_A`, independent of both `α` and
`c`, that guarantees her regret is `O(T^β)` against such a Bob. Then there exists a Bob valuation
and strategy that guarantees Bob's regret is `O(T^β)` but ensures Alice's regret is `Ω(T)` when
using `S_A`.

**Formalization Note.** The statement is the printed implication for one Alice density `vA ∈ V(δ,Δ)` and one
deterministic strategy `SA` (fixed before `α` and `c`, so "independent of both α and c"). Its
hypothesis: for every `α < 1` and `c > 0` there are `C, T₀` (which may depend on `α, c`) such that
for every `T ≥ T₀` Alice's regret is at most `C·T^β` against every Bob whose regret on the played
history is at most `c·T^α`. "Such a Bob" has a density in the class the Lemma 1 transport produces
from the proof's `v¹_B, v²_B` (values in `[1/4, 7/4]`, eq. (128), p. 50): `δ/4 ≤ vB ≤ 7Δ/4`,
normalized; the hypothesis ranges over that class and the constructed Bob lies in it. Conclusion:
one Bob density (independent of `T`), constants `C'` and `c'' > 0` and a threshold `T₁`, and for
each `T ≥ T₁` a Bob strategy with regret at most `C'·T^β` and Alice's regret at least `c''·T`. -/
theorem proposition_9 (k : ℕ) (hk : 2 ≤ k) (β : ℝ) (hβ : β < 1) (δ Δ : ℝ) (hδ : 0 < δ)
    (hδΔ : δ ≤ Δ) (vA : ℝ → ℝ) (hvA : IsDensity δ Δ vA) (SA : AliceStrategy (kCutGame k))
    (hSA : ∀ α : ℝ, α < 1 → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB → ∀ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ c * (T : ℝ) ^ α →
          regA (kCutGame k) vA vB SA SB T ≤ C * (T : ℝ) ^ β) :
    ∃ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB ∧ ∃ C' : ℝ, ∃ c'' : ℝ, 0 < c'' ∧ ∃ T₁ : ℕ,
      ∀ T : ℕ, T₁ ≤ T → ∃ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ β ∧
          c'' * (T : ℝ) ≤ regA (kCutGame k) vA vB SA SB T := by sorry

end DuelingMultiPieces
