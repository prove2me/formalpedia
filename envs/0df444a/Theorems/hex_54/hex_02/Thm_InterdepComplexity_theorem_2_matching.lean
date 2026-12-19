-- Prove2me | Theorems.hex_54.hex_02.Thm_InterdepComplexity_theorem_2_matching
-- name    : InterdepComplexity.theorem_2_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:19:36.464097+00:00
-- url     : https://prove2.me/theorems/540209ea-ec1c-598a-b754-cfa354773330
-- title:
--   Proof of Theorem 2: for $k=2$, $\mathrm{Det}_\gamma$ is a graph matching of size $|V|-|E'|$ in $E'''$
-- statement:
--   The graph form of the binary-signal reduction in the proof of Theorem 2.
--
--   Let $n$ agents have binary signals ($k=2$), let $\rho_i(s)>0$ be performance ratios and let $\sigma$ be a collection of strict (asymmetric) signal orders. For $\gamma\ge 1$ let $E$ be the hypergraph of Lemma 4.4 on the vertex set $V=[2]^n$: its hyperedges are the sets $\{(s_i,s_{-i})\mid s_i\in S\}$ with $S$ closed upwards under $\sigma_i(s_{-i})$ and $\rho_i\ge 1/\gamma$ on the whole set. Write
--
--   1. $E'=\{s\in V \mid \{s\}\in E\}$ for the profiles that may be left alone (covered by a singleton hyperedge);
--   2. $E'''$ for the hyperedges of $E$ with two elements and at least one element outside $E'$ (the paper's $E''$ minus the pairs inside $E'$).
--
--   **Statement.**
--
--   1. Every edge of $E'''$ has exactly one endpoint outside $E'$.
--   2. There is a deterministic truthful rule $x\in TD(\sigma)$ with ratio $R(\rho,x)\le\gamma$ if and only if the graph $(V,E''')$ has a matching (a set of pairwise disjoint edges) of size
--   $$
--   |V|-|E'| .
--   $$
--
--   So answering $\mathrm{Det}_\gamma$ for binary signals is a maximum-cardinality matching problem in a graph with $2^n$ vertices and $O(n2^n)$ edges; this is the reduction through which the paper derives the $N^{1+o(1)}$ bound of Theorem 2 from an almost-linear matching algorithm (or $O(N^{3/2})$ with Hopcroft–Karp).
--
--   **Formalization Note.** The hypergraph is `detHyperedges ρ σ γ` of the definition file of Lemma 4.3/4.4; vertices are all profiles of `Profile n 2`; strictness is the hypothesis `hasym`; the matching is a finite set of two-element hyperedges, pairwise disjoint. The equivalence goes through Lemma 4.4 (perfect matchings of the hypergraph) and the structural facts of `theorem_2_hypergraph`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Theorem 2, p. 26 (PDF 27): construction of E', E'', E''' and 'there exists a solution if and only if G has a matching of size |V|-|E'|'

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations

namespace InterdepComplexity

open Classical in
/-- **Proof of Theorem 2, graph form** (Loiseau, Mauras and Xu, Complexity of Auctions with
Interdependence, arXiv:2603.18668v1, proof of Theorem 2, p. 26 (PDF 27)). For `k = 2` and strict
orders, with `E` the hypergraph of Lemma 4.4, `E'` its singleton hyperedges and `E'''` its
two-element hyperedges with a vertex outside `E'`: every edge of `E'''` has exactly one vertex
outside `E'`, and a `γ`-approximate deterministic truthful rule exists iff `(V, E''')` has a
matching of size `|V| − |E'|`. -/
theorem theorem_2_matching {n : ℕ} (ρ : Fin n → Profile n 2 → ℝ)
    (hρ : ∀ i s, 0 < ρ i s) (σ : SignalOrders n 2)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∀ e ∈ detHyperedges ρ σ γ, e.card = 2 →
      (∃ s ∈ e, {s} ∉ detHyperedges ρ σ γ) →
        ∃! s, s ∈ e ∧ {s} ∉ detHyperedges ρ σ γ) ∧
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ M : Finset (Finset (Profile n 2)),
        (∀ e ∈ M, e ∈ detHyperedges ρ σ γ ∧ e.card = 2 ∧
          ∃ s ∈ e, {s} ∉ detHyperedges ρ σ γ) ∧
        (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint e e') ∧
        M.card = Fintype.card (Profile n 2) -
          (Finset.univ.filter (fun s => {s} ∈ detHyperedges ρ σ γ)).card) := by sorry

end InterdepComplexity
