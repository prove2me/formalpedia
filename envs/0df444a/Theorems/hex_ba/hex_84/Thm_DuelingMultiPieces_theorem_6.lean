-- Prove2me | Theorems.hex_ba.hex_84.Thm_DuelingMultiPieces_theorem_6
-- name    : DuelingMultiPieces.theorem_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:40.03447+00:00
-- url     : https://prove2.me/theorems/ba8492f8-b0c6-55b8-be24-10abee46496b
-- title:
--   Theorem 6 — randomized RW query complexity of ε-Stackelberg k-cuts is O(k/ε) and Ω(1/ε)
-- statement:
--   There are absolute constants $c,C>0$ such that for every $k\ge2$, every $\varepsilon>0$ and all $0<\delta\le1\le\Delta$, the randomized Robertson–Webb query complexity $R$ of computing an ε-Stackelberg k-cut allocation, over inputs with Alice's density in $V(\delta,\Delta)$ and Bob's density normalized with values in $[\delta/2,2\Delta]$, satisfies $c/\varepsilon\le R\le C(k/\varepsilon+1)$.
--
--   Differences from the source:
--   - reading: inputs: densities of the model (class V, constants unspecified) → Alice's density in V(δ,Δ), Bob's normalized with values in [δ/2, 2Δ]; 0 < δ ≤ 1 ≤ Δ; reason: the hard inputs are a uniform Alice and Bob's σ²_{w;z} (values in [3/5, 2], p. 52), the class the Lemma 1 transport gives (as in Props 3, 5); δ ≤ 1 ≤ Δ only excludes an empty class V(δ,Δ)
--   - reading: randomized protocol: expectation 'over the coin tosses of the protocol', success probability ≥ 9/10 on each input → a probability space (Ω, P) with a deterministic protocol for each ω; success event and query count measurable in ω; infimum over such protocols of the worst-case expected query count; reason: covers coin-tossing decision trees; measurability is what makes 'probability' and 'expectation' meaningful
--   - reading: O(k/ε) → C·(k/ε + 1) with an absolute C, for every ε > 0; reason: for ε ≤ 1 the +1 is dominated by k/ε; for ε ≥ 1/2 the task is envy-freeness, which still needs at least one query, so a pure C·k/ε bound cannot hold as ε → ∞
--   - reading: Ω(1/ε) → ∃ c > 0 chosen before k, ε, δ, Δ; reason: the proof's constant is absolute
--   - encoding: RW protocol: Cut_i(α), Eval_i(y) on established cut points, output demarcated by discovered cut points → decision tree Protocol k; 0 and 1 established from the start; a query with α ∉ [0,1], an unestablished index or a non-monotone output counts as failure; reason: Lean convention; the cake's endpoints are known to every protocol, and invalid queries are outside the model
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 6, p. 6

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_28.hex_9e.Def_DuelingMultiPieces_RWModel

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Theorem 6** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Theorem 6, p. 6; proof p. 52). Let `ε > 0`. The randomized query complexity
of computing an ε-Stackelberg allocation with `k ≥ 2` cuts in the RW query model is `O(k/ε)` and
`Ω(1/ε)`.

**Formalization Note.** The input class is Alice's density in `V(δ,Δ)` and Bob's in the class the uniform-Alice
construction transported by Lemma 1 lies in (`δ/2 ≤ vB ≤ 2Δ`, normalized; the hard inputs are a
uniform Alice and Bob's `σ²_{w;z}`, values in `[3/5, 2]`). `δ ≤ 1 ≤ Δ` is forced by normalization
(otherwise `V(δ,Δ)` is empty). The randomized complexity is the infimum over randomized protocols
succeeding with probability `≥ 9/10` on every input of the worst-case expected number of queries. Both constants `c, C > 0` are absolute and chosen before `k ≥ 2`,
`ε > 0`, `δ` and `Δ`. The upper bound is `C·(k/ε + 1)` (the `+ 1` covers `ε ≥ 1/2`, where the task
is envy-freeness; for `ε ≤ 1` it is dominated by `k/ε`). -/
theorem theorem_6 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ Δ →
        ENNReal.ofReal (c / ε) ≤ randQueryComplexity k ε (fun vA vB => IsDensity δ Δ vA ∧ IsDensity (δ / 2) (2 * Δ) vB) ∧
          randQueryComplexity k ε (fun vA vB => IsDensity δ Δ vA ∧ IsDensity (δ / 2) (2 * Δ) vB) ≤ ENNReal.ofReal (C * ((k : ℝ) / ε + 1)) := by sorry

end DuelingMultiPieces
