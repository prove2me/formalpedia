-- Prove2me | Theorems.hex_58.hex_14.Thm_DuelingMultiPieces_proposition_11
-- name    : DuelingMultiPieces.proposition_11
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:48:47.937484+00:00
-- url     : https://prove2.me/theorems/58148005-0dca-5a5a-8f87-4ac7a9d87d52
-- title:
--   Proposition 11 — Ω(1/ε) randomized RW query complexity for ε-Stackelberg k-cuts
-- statement:
--   There is an absolute constant $c>0$ such that for every $k\ge2$, every $\varepsilon>0$ and all $0<\delta\le1\le\Delta$, the randomized Robertson–Webb query complexity of finding an ε-Stackelberg k-cut allocation, over inputs with Alice's density in $V(\delta,\Delta)$ and Bob's density normalized with values in $[\delta/2,2\Delta]$, is at least $c/\varepsilon$.
--
--   Differences from the source:
--   - reading: inputs: densities of the model (class V, constants unspecified) → Alice's density in V(δ,Δ), Bob's normalized with values in [δ/2, 2Δ]; 0 < δ ≤ 1 ≤ Δ; reason: the hard inputs are a uniform Alice and Bob's σ²_{w;z} (values in [3/5, 2], p. 52), the class the Lemma 1 transport gives (as in Props 3, 5); δ ≤ 1 ≤ Δ only excludes an empty class V(δ,Δ)
--   - reading: randomized protocol: expectation 'over the coin tosses of the protocol', success probability ≥ 9/10 on each input → a probability space (Ω, P) with a deterministic protocol for each ω; success event and query count measurable in ω; infimum over such protocols of the worst-case expected query count; reason: covers coin-tossing decision trees; measurability is what makes 'probability' and 'expectation' meaningful
--   - reading: Ω(1/ε) → ∃ c > 0 chosen before k, ε, δ, Δ; reason: the proof's constant (w = 14ε, 1/(48w) queries) is absolute and uses k = 2 densities for every k
--   - encoding: RW protocol: Cut_i(α), Eval_i(y) on established cut points, output demarcated by discovered cut points → decision tree Protocol k; 0 and 1 established from the start; a query with α ∉ [0,1], an unestablished index or a non-monotone output counts as failure; reason: Lean convention; the cake's endpoints are known to every protocol, and invalid queries are outside the model
-- source:
--   Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 11, p. 52

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_28.hex_9e.Def_DuelingMultiPieces_RWModel

namespace DuelingMultiPieces

open MeasureTheory Set

/-- **Proposition 11** (Brânzei and Phillips, Dueling over Multiple Pieces of Dessert, arXiv:2602.11486v1, Proposition 11, p. 52). The randomized query complexity of finding an
ε-Stackelberg cut in the k-cut game for `k ≥ 2` is `Ω(1/ε)`.

**Formalization Note.** The input class is Alice's density in `V(δ,Δ)` and Bob's in the class the uniform-Alice
construction transported by Lemma 1 lies in (`δ/2 ≤ vB ≤ 2Δ`, normalized; the hard inputs are a
uniform Alice and Bob's `σ²_{w;z}`, values in `[3/5, 2]`). `δ ≤ 1 ≤ Δ` is forced by normalization
(otherwise `V(δ,Δ)` is empty). The randomized complexity is the infimum over randomized protocols
succeeding with probability `≥ 9/10` on every input of the worst-case expected number of queries. `Ω(1/ε)` is an explicit constant `c > 0` chosen before `k`, `ε`,
`δ` and `Δ`. -/
theorem proposition_11 :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ Δ →
        ENNReal.ofReal (c / ε) ≤ randQueryComplexity k ε (fun vA vB => IsDensity δ Δ vA ∧ IsDensity (δ / 2) (2 * Δ) vB) := by sorry

end DuelingMultiPieces
