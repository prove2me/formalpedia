-- Prove2me | Theorems.hex_d5.hex_4c.Thm_InterdepComplexity_lemma_4_4
-- name    : InterdepComplexity.lemma_4_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:20:51.802595+00:00
-- url     : https://prove2.me/theorems/d54c6865-3960-5694-af94-4d9d7e8e75ec
-- title:
--   Lemma 4.4: deterministic $\alpha$-approximation iff a perfect matching in a hypergraph
-- statement:
--   Given positive ratios $\rho$, signal orderings $\sigma$ and $\alpha\ge1$: there is $x\in TD(\sigma)$ with $R(\rho,x)\le\alpha$ if and only if the hypergraph with vertex set $[k]^n$ and hyperedges $E=\bigcup_i\{e\in E_i\mid \rho_i(s)\ge1/\alpha\ \forall s\in e\}$ has a perfect matching, where $E_i$ consists of the sets $\{(s_i,s_{-i})\mid s_i\in S\}$ with $S\subseteq[k]$ closed upwards under $\sigma_i(s_{-i})$.
--
--   Differences from the source:
--   - generalization: parameters $(\rho,\sigma)$ of a value or cost setting → any positive $\rho$ and any relations $\sigma$; reason: the equivalence uses neither the form of $\rho$ nor of $\sigma$
--   - encoding: hyperedges, matchings → hyperedges are `Finset`s of profiles; a perfect matching is a set $M\subseteq E$ with every profile in exactly one edge of $M$; reason: the paper's definitions (p. 15)
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 4.4, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

namespace InterdepComplexity

/-- **Lemma 4.4** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Lemma 4.4, p. 15 (PDF 16)). Given parameters `(ρ, σ)` and `α ≥ 1`, there is a
mechanism `x ∈ TD(σ)` with `R(ρ, x) ≤ α` if and only if the hypergraph with vertices `[k]^n` and
hyperedges `E = ⋃_i {e ∈ E_i | ∀ s ∈ e, ρ_i(s) ≥ 1/α}` has a perfect matching, where `E_i` is the
set of `{(s_i, s_{-i}) | s_i ∈ S}` over `S ⊆ [k]` and `s_{-i}` with `S` closed upwards under
`σ_i(s_{-i})`.

**Formalization Note.** Vertices are all profiles (`Profile n k`), hyperedges are
`detHyperedges ρ σ α`, a perfect matching is `IsPerfectMatching`. Stated for every table of
positive ratios and every collection of relations `σ` (the paper's parameters are a special
case). -/
theorem lemma_4_4 {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) (hρ : ∀ i s, 0 < ρ i s)
    (σ : SignalOrders n k) (α : ℝ) (hα : 1 ≤ α) :
    (∃ x ∈ detTruthful σ, ratioD ρ x ≤ α) ↔
      ∃ M : Set (Finset (Profile n k)), IsPerfectMatching (detHyperedges ρ σ α) M := by sorry

end InterdepComplexity
