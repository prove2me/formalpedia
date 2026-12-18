-- Prove2me | Theorems.hex_cf.hex_ca.Thm_InterdepComplexity_proposition_4_14
-- name    : InterdepComplexity.proposition_4_14
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:20:56.92234+00:00
-- url     : https://prove2.me/theorems/cfca7cb6-2cff-506a-9080-01cad248fe05
-- title:
--   Proposition 4.14: monotone $\alpha$-single crossing implies no $\alpha$-deterministic conflict pair; converse fails for $\alpha>1$
-- statement:
--   Let $n=2$. (i) For every $k$ and $\alpha\ge1$, if positive value functions are non-decreasing and $\alpha$-single crossing, then $(\rho,\sigma)$ induced by them has no $\alpha$-deterministic conflict pair. (ii) The same for non-increasing $\alpha$-single-crossing cost functions. (iii) For every $\alpha>1$ there are non-decreasing positive value functions with $k=2$ that are not $\alpha$-single crossing and have no $\alpha$-deterministic conflict pair. (iv) For every $\alpha>1$ there are non-increasing positive cost functions with $k=2$ that are not $\alpha$-single crossing and have no $\alpha$-deterministic conflict pair.
--
--   Differences from the source:
--   - reading: "monotone" → non-decreasing values, non-increasing costs; reason: the paper's monotone notion (p. 4)
--   - reading: "the converse does not hold when $\alpha>1$" (for "a value or a cost setting") → for every $\alpha>1$ a monotone value setting and a monotone cost setting, each with $n=k=2$, without $\alpha$-deterministic conflict pair and not $\alpha$-single crossing; reason: the proposition concerns value and cost settings; the paper's example (p. 22) is such a value setting for each $\alpha>1$, and its reciprocals $c=1/v$ (same $\rho$ and $\sigma$) are such a cost setting
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Proposition 4.14, p. 21 (PDF 22)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

namespace InterdepComplexity

/-- **Proposition 4.14** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Proposition 4.14, p. 21 (PDF 22)). When `n = 2`, for a given `α ≥ 1`, if a
value or a cost setting is monotone and `α`-single crossing, then there is no `α`-deterministic
conflict pair. The converse does not hold when `α > 1`.

Four clauses: (i) monotone (non-decreasing) `α`-single-crossing value functions have no
`α`-deterministic conflict pair for `(ρ, σ)` induced by them; (ii) the same for monotone
(non-increasing) `α`-single-crossing cost functions; (iii) for every `α > 1` there are monotone
value functions (`n = k = 2`, the paper's example) with no `α`-deterministic conflict pair that
are not `α`-single crossing; (iv) the same for monotone cost functions (the converse fails in
the cost setting too; the reciprocals `c = 1/v` of the paper's example witness it).

**Formalization Note.** Agents `0, 1 : Fin 2` are the paper's agents 1, 2; values and costs are
positive reals; every `k` (the number of signals) is allowed in (i) and (ii). -/
theorem proposition_4_14 :
    (∀ (k : ℕ) (α : ℝ), 1 ≤ α → ∀ v : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < v i s) →
      IsNondecreasing v → IsSingleCrossingValues α v →
        ¬ ∃ a b, IsDetConflictPair (valueRatios v) (valueOrders v) α a b) ∧
    (∀ (k : ℕ) (α : ℝ), 1 ≤ α → ∀ c : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < c i s) →
      IsNonincreasing c → IsSingleCrossingCosts α c →
        ¬ ∃ a b, IsDetConflictPair (costRatios c) (costOrders c) α a b) ∧
    (∀ α : ℝ, 1 < α → ∃ v : Fin 2 → Profile 2 2 → ℝ, (∀ i s, 0 < v i s) ∧
      IsNondecreasing v ∧ ¬ IsSingleCrossingValues α v ∧
        ¬ ∃ a b, IsDetConflictPair (valueRatios v) (valueOrders v) α a b) ∧
    (∀ α : ℝ, 1 < α → ∃ c : Fin 2 → Profile 2 2 → ℝ, (∀ i s, 0 < c i s) ∧
      IsNonincreasing c ∧ ¬ IsSingleCrossingCosts α c ∧
        ¬ ∃ a b, IsDetConflictPair (costRatios c) (costOrders c) α a b) := by sorry

end InterdepComplexity
