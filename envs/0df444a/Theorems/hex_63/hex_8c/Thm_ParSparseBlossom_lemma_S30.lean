-- Prove2me | Theorems.hex_63.hex_8c.Thm_ParSparseBlossom_lemma_S30
-- name    : ParSparseBlossom.lemma_S30
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:41.559661+00:00
-- url     : https://prove2.me/theorems/638cbeb1-3a08-511f-8ab9-af6b20e07a84
-- title:
--   Lemma S30 — each $A_{k,i}=P(N_{k,i})\cap D$ decomposes into processing clusters of level $\le k$
-- statement:
--   Let $D$ be the detection events of a faulty-edge set $N$ on a finite graph with positive weights. Let the edge scales satisfy (S47) and (S124), the vertex scales (S37) and (S148), and assume every associated processing cluster $P(N_{k,i})$ is a $(d^V_k,b^V_k)_V$-cluster in $\hat D_k$. Then for every level-$k$ error cluster $N_{k,i}$ there is a set $I_{k,i}$ of Algorithm-1 processing clusters $C_{k',j}$ of levels $1\le k'\le k$ with
--   $$A_{k,i}:=P(N_{k,i})\cap D=\bigsqcup_{(k',j)\in I_{k,i}}(C_{k',j}\cap D);$$
--   in particular every active detector of $P(N_{k,i})$ belongs to a processing cluster of level at most $k$.
--
--   Differences from the source:
--   - reading: "each associated processing cluster P(N_{k,i}) satisfies the corresponding (d^V_k, b^V_k)_V-cluster condition" (ambient set unstated) → P(N_{k,i}) is a (d^V_k, b^V_k)_V-cluster in D̂_k; reason: the proof ((S169), (S176)) uses separation larger than b^V_k from the other detection events incident to N_k, i.e. from D̂_k; this is the set of Lemma S29
--   - reading: the observed detection events D (SI notation: N ⊆ E denotes the faulty-edge set that induces D, p. 17) → D = W.syndrome N, the non-boundary vertices of odd degree in a faulty-edge set N; reason: standing notation of the Supplementary Information; excluded: detection-event sets induced by no edge set (for those global sparse blossom need not stop)
--   - reading: the processing clusters C_{k',j} → the clusters produced by Algorithm 1 from D with the vertex scales (alg1Clusters); reason: "the processing-cluster construction" of Definition S23
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S30, p. 33

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S30 (arXiv:2609.12262v1, p. 33), decomposition into processing clusters: let `D` be the
detection events of the faulty-edge set `N`, and for each level-`k` error cluster `N_{k,i}` let
`A_{k,i} = P(N_{k,i}) ∩ D`. Assume each `P(N_{k,i})` is a `(d^V_k, b^V_k)_V`-cluster in `D̂_k` and the
parameters satisfy the conditions of Lemmas S22 and S26. Then for every level-`k` error cluster there
is a set `I_{k,i}` of Algorithm-1 processing clusters of levels `1 ≤ k' ≤ k` with
`A_{k,i} = ⊔_{(k', j) ∈ I_{k,i}} (C_{k',j} ∩ D)`; in particular every active detector in
`P(N_{k,i})` belongs to a processing cluster of level at most `k`. -/
theorem lemma_S30 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dE bE dV bV : ℕ → ℝ) (hscE : ScaleSeq dE bE) (hscV : ScaleSeq dV bV)
    (hS22 : CondS22 W.wmax dE bE) (hS26 : CondS26 dV bV) (N : Set W.G.edgeSet)
    (hP : ∀ k C, W.IsErrCluster dE bE N k C →
      W.VIsCluster (W.hatD dE bE (W.syndrome N) N k) (dV k) (bV k) (W.assocP (W.syndrome N) C))
    (k : ℕ) (C : Set W.G.edgeSet) (hC : W.IsErrCluster dE bE N k C) :
    (∃ Ix : Set (ℕ × Set V),
      (∀ p ∈ Ix, 1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 ∈ W.alg1Clusters dV bV (W.syndrome N) p.1) ∧
      W.assocP (W.syndrome N) C ∩ W.syndrome N = ⋃ p ∈ Ix, p.2 ∩ W.syndrome N ∧
      (∀ p ∈ Ix, ∀ q ∈ Ix, p ≠ q → Disjoint (p.2 ∩ W.syndrome N) (q.2 ∩ W.syndrome N))) ∧
    (∀ v ∈ W.assocP (W.syndrome N) C ∩ W.syndrome N, ∃ k' C', 1 ≤ k' ∧ k' ≤ k ∧
      C' ∈ W.alg1Clusters dV bV (W.syndrome N) k' ∧ v ∈ C') := by sorry

end ParSparseBlossom
