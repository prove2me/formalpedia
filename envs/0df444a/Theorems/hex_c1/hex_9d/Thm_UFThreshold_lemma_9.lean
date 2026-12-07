-- Prove2me | Theorems.hex_c1.hex_9d.Thm_UFThreshold_lemma_9
-- name    : UFThreshold.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T10:10:12.484524+00:00
-- url     : https://prove2.me/theorems/c19d6db4-6372-5a94-bab4-7b1f5ee1a88d
-- title:
--   Lemma 9 — stopping guarantee for extended UF clusters (corrected: disproved — both statements fail; the refutation is stated)
-- statement:
--   Lemma 9 of the paper (p. 8) is false as printed. This item states its refutation on the $X$-error detector graph $G$ of the S1 circuit, with the UF decoder run on the active detectors given by a set $N$ of faulty edges (the non-boundary vertices of odd degree in $N$), and with $f_k$ defined by
--
--   $$
--   f_k:=\begin{cases}1 & (k=0)\\ 1-\sum_{k''=0}^{k-1}\dfrac{(f_{k''}+1)(d_{k''}+1)}{(f_{k''}+1/2)(d_{k''}+1)+f_{k''}(b_{k''}-1)} & (k\ge1).\end{cases} \tag{19}
--   $$
--
--   1. (Statement 1 fails.) There are $d\ge3$, monotonically increasing sequences with $b_k\ge d_k>0$ satisfying, for every $k$, $d_k\ge1$ and $f_k>\frac{d_k+1}{b_k-1}>0$ (20), and a set $N$ of faulty edges all lying in clusters of some level ($\mathsf N_{K+1}=\emptyset$), such that at some step $t$ a level-$k$ extended UF cluster that is not stable merges, between steps $t$ and $t+1$, with a different level-$k'$ extended UF cluster, $k'\ge k$.
--   2. (Statement 2 fails.) There are $d\ge3$, sequences as in 1 and such a set $N$, such that some level-$k$ extended UF cluster at some step has a vertex at graph distance more than $\frac{d_k+1}{2f_k}$ from every vertex of the level-$k$ clusters of the error configuration it contains; hence $m_k>\frac{d_k+1}{2f_k}$.
--
--   Both are witnessed at $d=5$ with $d_k=1$ for all $k$: a level-0 cluster $\{\{u,w\},\{w,w_{\mathrm{bd}}\}\}$ ending at the boundary vertex of $w$ has the single active detector $u$, whose UF cluster must grow two edges to become valid. The paper's base case assumes it grows only $(d_0+1)/2$.
--
--   Differences from the source:
--   - correction: Lemma 9: under (19)-(20), (1) every level-k extended UF cluster stops growing before merging with other level-k′ (k′ ≥ k) extended UF clusters, and (2) m_k ≤ (d_k+1)/(2f_k) → the refutation: instances satisfying every hypothesis (with N_{K+1} = ∅) where (1) fails, and instances where (2) fails; reason: the base case of the proof assumes each level-0 UF cluster grows at most (d_0+1)/2, which fails when the cluster's single active detector must reach a boundary vertex. Counterexamples on the S1 X-error detector graph at d = 5, d_k = 1, b_0 = 3.5, b_k = 100·10^k (k ≥ 1), found and checked by a Pauli-frame simulation of the formalized circuit (DISPROOF.md §4). No corrected bound is supported: replacing (d_k+1)/2 by d_k+1 changes the fractions (24)-(26) and hence the recursion (19)
--   - correction: ∼_t joins half-edges in a common level-k cluster 'for some k ≥ 1' → for some k ≥ 0; reason: the proof's base case treats level-0 extended clusters, which do not exist if level-0 clusters are not merged; counterexample (2) is a single UF cluster containing the level-0 cluster, so it refutes statement 2 under the printed relation as well
--   - reading: margin m(C̃_t): 'maximum distance between active detectors in the highest level cluster and the boundary of C̃_t' (p. 8); 'from the boundary of the level-k cluster ... to the boundary of the level-k extended UF cluster' (p. 4) → MarginLE: every vertex of C̃_t within the bound of a vertex of a level-k cluster contained in C̃_t (p. 4 reading); reason: the counterexample vertex is at distance 2 from the active detector u and from every vertex of the cluster, so statement 2 fails under both readings
--   - reading: no hypothesis on unclustered edges → the witnesses satisfy N_{K+1} = ∅; reason: makes the refutation stronger: it applies on the event N_{k_0+1} = ∅ used in the proof of Theorem 3
--   - reading: 'stops growing before merging with other level-k′ (k′ ≥ k) extended UF clusters' → statement 1: merging between steps t and t+1 implies stability at step t (negated in the refutation); reason: formal content of 'stops growing before merging'
--   - reading: conditions (19)-(20) 'for every k', sequences of Definition S5 → (20) for all k ≥ 0, f_k by (19) for all k, and monotone b_k ≥ d_k > 0; reason: level-k clusters are defined through Definition S5, whose standing hypotheses (S30) apply
--   - encoding: half-edges; margins counted in half-edge steps → elements of V ∪ E (vertices and grown edges); margin measured over the vertices of the extended cluster in graph distance; reason: a cluster grown by half an edge contains the edge; vertices sit at integer distances
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Lemma 9, p. 8

import Mathlib
import Definitions.hex_7e.hex_4b.Def_UFThreshold_EdgeClustering
import Definitions.hex_ad.hex_38.Def_UFThreshold_Decoders
import Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph

namespace UFThreshold

/-- Lemma 9 (arXiv:2602.20238v2, p. 8) is false as printed; this item states its refutation.
On the `X`-error detector graph of the S1 circuit, with active detectors the non-boundary
vertices of odd degree in the faulty-edge set `N`, there are a distance `d ≥ 3`, scale sequences
satisfying the standing hypotheses (S30) and condition (20) for every `k` (with `f_k` of (19)),
and faulty-edge sets `N` all of whose edges lie in clusters of some level (`N_{K+1} = ∅`), such
that
1. (against statement 1) a level-`k` extended UF cluster merges, between steps `t` and `t+1`,
   with a different level-`k'` extended UF cluster (`k' ≥ k`) while it is not stable at step `t`;
2. (against statement 2) some level-`k` extended UF cluster has a vertex farther than
   `(d_k + 1)/(2 f_k)` from every vertex of every level-`k` cluster of the error configuration
   it contains, so `m_k > (d_k + 1)/(2 f_k)`.
Both are witnessed at `d = 5` with `d_k = 1` by level-0 clusters made of two edges
`{u, w}, {w, w_bd}` ending at a boundary vertex (DISPROOF.md). -/
theorem lemma_9 :
    (∃ d : ℕ, 3 ≤ d ∧ ∃ ds bs : ℕ → ℝ, ScaleSeq ds bs ∧
      (∀ k, 1 ≤ ds k ∧ 0 < (ds k + 1) / (bs k - 1) ∧
        (ds k + 1) / (bs k - 1) < lemma9F ds bs k) ∧
      ∃ N : Set (detGraph d ErrType.X).edgeSet,
        (∃ K : ℕ, unclustered (detGraph d ErrType.X) ds bs N (K + 1) = ∅) ∧
        ∃ (t k k' : ℕ) (X Y : Set (Elt (DetVertex d ErrType.X))), k ≤ k' ∧
          IsLevelExtCluster (detGraph d ErrType.X) ds bs N (detBoundary d ErrType.X)
            (edgeSyndrome (detGraph d ErrType.X) (detBoundary d ErrType.X) N) t k X ∧
          IsLevelExtCluster (detGraph d ErrType.X) ds bs N (detBoundary d ErrType.X)
            (edgeSyndrome (detGraph d ErrType.X) (detBoundary d ErrType.X) N) t k' Y ∧
          Y ≠ X ∧
          (∃ x ∈ X, ∃ y ∈ Y, Relation.EqvGen (extRel (detGraph d ErrType.X) ds bs N
            (detBoundary d ErrType.X)
            (edgeSyndrome (detGraph d ErrType.X) (detBoundary d ErrType.X) N) (t + 1)) x y) ∧
          ¬ IsStableExt (detGraph d ErrType.X) (detBoundary d ErrType.X)
            (edgeSyndrome (detGraph d ErrType.X) (detBoundary d ErrType.X) N) t X) ∧
    (∃ d : ℕ, 3 ≤ d ∧ ∃ ds bs : ℕ → ℝ, ScaleSeq ds bs ∧
      (∀ k, 1 ≤ ds k ∧ 0 < (ds k + 1) / (bs k - 1) ∧
        (ds k + 1) / (bs k - 1) < lemma9F ds bs k) ∧
      ∃ N : Set (detGraph d ErrType.X).edgeSet,
        (∃ K : ℕ, unclustered (detGraph d ErrType.X) ds bs N (K + 1) = ∅) ∧
        ∃ (t k : ℕ) (X : Set (Elt (DetVertex d ErrType.X))),
          IsLevelExtCluster (detGraph d ErrType.X) ds bs N (detBoundary d ErrType.X)
            (edgeSyndrome (detGraph d ErrType.X) (detBoundary d ErrType.X) N) t k X ∧
          ¬ MarginLE (detGraph d ErrType.X) ds bs N k X
            ((ds k + 1) / (2 * lemma9F ds bs k))) := by sorry

end UFThreshold
