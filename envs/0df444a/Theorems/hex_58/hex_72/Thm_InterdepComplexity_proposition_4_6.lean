-- Prove2me | Theorems.hex_58.hex_72.Thm_InterdepComplexity_proposition_4_6
-- name    : InterdepComplexity.proposition_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:08:43.27107+00:00
-- url     : https://prove2.me/theorems/58722c9a-f6c3-5afd-9cf9-a4b746114eb8
-- title:
--   Proposition 4.6: if $n=2$ or $k=2$, $T(\sigma)$ has only integral vertices
-- statement:
--   Let $\sigma$ be a collection of strict partial orders $\sigma_i(s_{-i})$ on $[k]$. If $n=2$ or $k=2$, every extreme point of $T(\sigma)$ has integer coordinates.
--
--   Differences from the source:
--   - generalization: $\sigma$ induced by values or costs → any collection of strict partial orders; reason: induced orderings are strict partial orders (p. 5); the proof (Lemma 4.5 and total unimodularity) uses only that
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Proposition 4.6, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-- **Proposition 4.6** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Proposition 4.6, p. 16 (PDF 17)). If `n = 2` or `k = 2`, then `T(σ)` has
only integral vertices.

**Formalization Note.** `σ` is any collection of strict (partial) orders `σ_i(s_{-i})` on `[k]`
(those induced by values or costs, p. 5, are a special case). Integral vertices: every extreme
point of `T(σ)` has integer coordinates. -/
theorem proposition_4_6 {n k : ℕ} (σ : SignalOrders n k)
    (hσ : ∀ i r, IsStrictOrder (Fin k) (σ i r)) (h : n = 2 ∨ k = 2) :
    HasIntegralVertices (truthfulPolytope σ) := by sorry

end InterdepComplexity
