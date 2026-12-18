-- Prove2me | Theorems.hex_d7.hex_4f.Thm_InterdepComplexity_proposition_4_8
-- name    : InterdepComplexity.proposition_4_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:08:41.951481+00:00
-- url     : https://prove2.me/theorems/d74f02ca-eeb1-51df-9523-d8d679d1c4c0
-- title:
--   Proposition 4.8: for $n\ge3$, $k\ge3$, $T(\sigma)$ can have fractional vertices
-- statement:
--   For every $n\ge3$ and $k\ge3$, the truthful polytope of $\sigma_i(s_{-i})=\{(s_i,s_i')\mid s_i<s_i'\}$ (the orderings of any strictly increasing value functions) has an extreme point with a non-integer coordinate.
--
--   Differences from the source:
--   - generalization: "$T(\sigma)$ may have some fractional vertices" (some value-induced $\sigma$) → the specific $\sigma$ of strictly increasing values, for every $n\ge3$, $k\ge3$; reason: the proof's witness; it is value-induced (e.g. $v_i(s)=1+\sum_j s_j$), so the statement implies the printed one
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Proposition 4.8, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-- **Proposition 4.8** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Proposition 4.8, p. 17 (PDF 18)). If `n ≥ 3` and `k ≥ 3`, then `T(σ)` may
have some fractional vertices: for every `n ≥ 3` and `k ≥ 3`, the truthful polytope of the
signal orderings of strictly increasing value functions, `σ_i(s_{-i}) = {(s_i, s'_i) | s_i < s'_i}`
(the orderings used in the proof), has an extreme point with a non-integer coordinate.

**Formalization Note.** `increasingOrders n k` is the orderings `valueOrders v` of any strictly
increasing value functions (e.g. `v_i(s) = 1 + ∑_j s_j`), so these `σ` are value-induced. -/
theorem proposition_4_8 (n k : ℕ) (hn : 3 ≤ n) (hk : 3 ≤ k) :
    ∃ x ∈ Set.extremePoints ℝ (truthfulPolytope (increasingOrders n k)),
      ∃ (i : Fin n) (s : Profile n k), ∀ z : ℤ, x i s ≠ z := by sorry

end InterdepComplexity
