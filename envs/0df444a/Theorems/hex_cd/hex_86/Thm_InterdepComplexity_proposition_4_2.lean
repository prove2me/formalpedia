-- Prove2me | Theorems.hex_cd.hex_86.Thm_InterdepComplexity_proposition_4_2
-- name    : InterdepComplexity.proposition_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:08:40.465459+00:00
-- url     : https://prove2.me/theorems/cd863c99-b7e8-515f-ae1a-157f9e2b0ce1
-- title:
--   Proposition 4.2: integral $T(\sigma)$ implies universal truthfulness
-- statement:
--   For any signal orderings $\sigma$: if every extreme point of $T(\sigma)$ is integral, then every $x\in T(\sigma)$ lies in the convex hull of $TD(\sigma)$, i.e. is universally truthful (a lottery over deterministic truthful rules, p. 6).
--
--   Differences from the source:
--   - generalization: $\sigma$ induced by values or costs → any collection of relations $\sigma$; reason: the proof uses only that $T(\sigma)$ is a polytope in $[0,1]^{[n]\times[k]^n}$
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Proposition 4.2, p. 14 (PDF 15)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-- **Proposition 4.2** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Proposition 4.2, p. 14 (PDF 15)). If the truthful polytope `T(σ)` has
integral vertices, then allocation rules in `T(σ)` satisfy the stronger notion of universal
truthfulness: every `x ∈ T(σ)` is a lottery over deterministic truthful rules, i.e. lies in the
convex hull of `TD(σ)` (p. 6: "the set of universally truthful mechanisms is the convex hull of
`TD(σ)`").

**Formalization Note.** Stated for every collection of relations `σ` (the paper's `σ`, induced
by values or costs, are a special case). -/
theorem proposition_4_2 {n k : ℕ} (σ : SignalOrders n k)
    (h : HasIntegralVertices (truthfulPolytope σ)) :
    truthfulPolytope σ ⊆ convexHull ℝ (detTruthful σ) := by sorry

end InterdepComplexity
