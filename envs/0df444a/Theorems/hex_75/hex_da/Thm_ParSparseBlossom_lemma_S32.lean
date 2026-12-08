-- Prove2me | Theorems.hex_75.hex_da.Thm_ParSparseBlossom_lemma_S32
-- name    : ParSparseBlossom.lemma_S32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:49.012489+00:00
-- url     : https://prove2.me/theorems/75da7658-8ff3-5b4b-900b-2ac279957d8d
-- title:
--   Lemma S32 — direct execution on $P(N_{k,i})$ equals the hierarchical execution of its decomposition
-- statement:
--   Under the hypotheses of Lemma S30 (finite graph, even positive integer weights), let $N_{k,i}$ be a level-$k$ error cluster, $A=P(N_{k,i})\cap D$, and $\mathrm{Dec}(P(N_{k,i}))$ the Algorithm-1 processing clusters of levels $\le k$ whose detection events lie in $A$ (the clusters indexed by $I_{k,i}$ of Lemma S30). Then for every tie-breaking rule the direct sparse-blossom execution on $P(N_{k,i})$ (detection events $A$) and the hierarchical execution of $\mathrm{Dec}(P(N_{k,i}))$ both terminate and produce the same final matching result.
--
--   Differences from the source:
--   - reading: "assume that the clustering parameters satisfy the conditions of Lemma S26" → the hypotheses of Lemma S30, which include those of Lemma S26; reason: Dec(P(N_{k,i})) is defined through the index set I_{k,i} of Lemma S30, which exists under Lemma S30's hypotheses
--   - reading: Dec(P(N_{k,i})) = {C_{k',j} : (k', j) ∈ I_{k,i}} → the Algorithm-1 clusters of level ≤ k with C ∩ D ⊆ A; reason: by Lemma S30 these are exactly the clusters of the decomposition (the clusters partition D)
--   - reading: "the same final matching result" → SameDecoding: both terminate with equal matching results and equal predicted observable flips; reason: the decoding output is a function of the matching result
--   - reading: hierarchical execution rule (pp. 10-11, 31): all active processing clusters above the stopping level run concurrently; stopped configurations are inherited, touched ones absorbed → level-sequential execution: at level k each cluster runs from fresh trees on its detection events (those not already in an inherited configuration) together with all configurations inherited from lower levels; touched configurations are absorbed into its stopped configuration; reason: concurrency of different levels changes only the runtime, which the proofs charge level by level ((S236)); detection events shared with a lower-level cluster continue from their inherited state
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S32, p. 36

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S32 (arXiv:2609.12262v1, p. 36), equivalence under hierarchical decomposition: under the
hypotheses of Lemma S30 (which define `I_{k,i}`), let `N_{k,i}` be a level-`k` error cluster,
`A = P(N_{k,i}) ∩ D` and `Dec(P(N_{k,i}))` the Algorithm-1 processing clusters of levels `≤ k`
whose detection events lie in `A`. Then the direct sparse-blossom execution on `P(N_{k,i})`
(detection events `A`) and the hierarchical execution of `Dec(P(N_{k,i}))` both terminate and give
the same final matching result (for every tie-breaking rule; even positive integer weights). -/
theorem lemma_S32 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (dE bE dV bV : ℕ → ℝ) (hscE : ScaleSeq dE bE)
    (hscV : ScaleSeq dV bV) (hS22 : CondS22 W.wmax dE bE) (hS26 : CondS26 dV bV)
    (N : Set W.G.edgeSet)
    (hP : ∀ k C, W.IsErrCluster dE bE N k C →
      W.VIsCluster (W.hatD dE bE (W.syndrome N) N k) (dV k) (bV k) (W.assocP (W.syndrome N) C))
    (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ) (k : ℕ) (C : Set W.G.edgeSet)
    (hC : W.IsErrCluster dE bE N k C) :
    WGraph.SameDecoding
      (W.ExecFinal ρ (W.assocP (W.syndrome N) C ∩ W.syndrome N)
        (fun k' => {C' | k' ≤ k ∧ C' ∈ W.alg1Clusters dV bV (W.syndrome N) k' ∧
          C' ∩ W.syndrome N ⊆ W.assocP (W.syndrome N) C ∩ W.syndrome N}))
      (W.GlobalFinal ρ (W.assocP (W.syndrome N) C ∩ W.syndrome N)) := by sorry

end ParSparseBlossom
