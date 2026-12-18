-- Prove2me | Theorems.hex_af.hex_73.Thm_ParSparseBlossom_theorem_4
-- name    : ParSparseBlossom.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:24:42.668699+00:00
-- url     : https://prove2.me/theorems/af734fb7-3076-5aaf-be9e-7a6785732ef2
-- title:
--   Theorem 4 — Algorithm 1 builds the processing-cluster hierarchy, each level-$k$ cluster a $(d^V_k,b^V_k)_V$-cluster (corrected: termination needs $d^V_k\to\infty$)
-- statement:
--   Let $G$ be a finite graph with positive weights and boundary vertices, $N\subseteq E$ a faulty-edge set whose detection-event set $D$ (non-boundary vertices of odd degree in $N$) is nonempty, and $(d^V_k),(b^V_k)$ vertex scale sequences with (S37). Then (1) every level-$k$ processing cluster $C$ produced by Algorithm 1 lies in $D\cup V_{bd}$, contains a detection event, satisfies the parity condition (16), and satisfies the $(d^V_k,b^V_k)_V$-cluster condition: $C\cap D$ is a $(d^V_k,b^V_k)_V$-cluster in the level-$k$ residual set $D_k$; (2) if moreover $d^V_k\to\infty$, Algorithm 1 terminates (its residual set becomes empty after finitely many levels) and its output is a hierarchy of processing clusters in the sense of Definition 3 (every detection event lies in exactly one cluster).
--
--   Differences from the source:
--   - correction: parameters for level-k processing clusters (no growth condition) → the termination and hierarchy clause (2) assumes d^V_k → ∞; clause (1), the per-cluster properties including the (d^V_k, b^V_k)_V-cluster condition, holds for every parameter choice with (S37); reason: "constructs the hierarchy" includes termination of the while loop, which fails for bounded scales: two detection events at vertex distance larger than sup d^V_k and farther than every b^V_k/2 from the boundary are never accepted. Every parameter choice of the paper (S191), (S285)-(S292) diverges; excluded cases: bounded d^V_k
--   - reading: the observed detection events D (SI notation: N ⊆ E denotes the faulty-edge set that induces D, p. 17) → D = W.syndrome N, the non-boundary vertices of odd degree in a faulty-edge set N; reason: standing notation of the Supplementary Information; excluded: detection-event sets induced by no edge set (for those global sparse blossom need not stop)
--   - reading: exploring regions of radius b^V_k/2 "touch"; a component "satisfies the parity condition" → regions of u, v touch iff d_V(u, v) ≤ b^V_k; the component's processing cluster contains the boundary vertices within d_V-distance b^V_k/2 of its events, and parity is checked on it; reason: regions grow continuously along edges; this is the geometric meaning of Definition 3/S23 and Algorithm 1
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Theorem 4, p. 10

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Theorem 4 (arXiv:2609.12262v1, p. 10), construction of the processing-cluster hierarchy
(corrected: termination needs diverging diameter scales): for a finite weighted graph with positive
weights, a nonempty detection-event set `D` induced by a faulty-edge set `N`, and vertex scale
sequences with (S37), (1) every level-`k` processing cluster `C` produced by Algorithm 1 lies in
`D ∪ V_bd`, has nonempty detection-event set, satisfies the parity condition (16), and `C ∩ D` is a
`(d^V_k, b^V_k)_V`-cluster in the level-`k` residual set `D_k` (the "in particular" clause, for any
such parameters); (2) if moreover `d^V_k → ∞`, Algorithm 1 terminates (the residual set becomes
empty) and its output is a hierarchy of processing clusters (Definition 3: every detection event in
exactly one cluster). -/
theorem theorem_4 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dV bV : ℕ → ℝ) (hsc : ScaleSeq dV bV)
    (N : Set W.G.edgeSet) (hD : (W.syndrome N).Nonempty) :
    (∀ k, ∀ C ∈ W.alg1Clusters dV bV (W.syndrome N) k,
      1 ≤ k ∧ C ⊆ W.syndrome N ∪ W.bd ∧ (C ∩ W.syndrome N).Nonempty ∧
      W.ParityOK (W.syndrome N) C ∧
      W.VIsCluster (W.alg1Resid dV bV (W.syndrome N) k) (dV k) (bV k) (C ∩ W.syndrome N)) ∧
    (Tendsto dV atTop atTop →
      (∃ K : ℕ, W.alg1Resid dV bV (W.syndrome N) (K + 1) = ∅) ∧
      W.IsHierarchy (W.syndrome N) dV bV (W.alg1Clusters dV bV (W.syndrome N))) := by sorry

end ParSparseBlossom
