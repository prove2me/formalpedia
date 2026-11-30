-- Prove2me | Theorems.hex_69.hex_86.Thm_WeightedThreeSetPacking_Main_nonfinal_decomposition
-- name    : WeightedThreeSetPacking.Main.nonfinal_decomposition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:43:15.763688+00:00
-- url     : https://prove2.me/theorems/6986a072-37fc-4345-9c74-850c2102f373
-- title:
--   Decomposition of the non-final layer classes into bounded groups
-- statement:
--   Let $(G,w,A,O)$ be a weighted conflict graph satisfying the standing assumptions, with cutoff $\ell=7$ and thresholds $\kappa_i$ fixed as in the paper, and let $S_1,S_2,S_3$ be the first three layer classes of Thiery's recursive decomposition of $A$. Then $S_1\cup S_2\cup S_3$ can be partitioned into pairwise disjoint sets $\mathcal G_1,\dots,\mathcal G_m$,
--
--   $$S_1\cup S_2\cup S_3=\mathcal G_1\,\dot\cup\,\cdots\,\dot\cup\,\mathcal G_m,$$
--
--   each of which is a group in the sense of `NonfinalGroup`: it has at most $s_0$ vertices and is partitioned into root pieces (connected by arcs of layer at most $q$ inside $S_q$, with at least $7$ vertices) and pendant pieces (connected, attached to a lower class of the same group by a bridge arc of layer exactly $q$), none of which splits a lower-layer component of its own class.
--
--   This is the analogue of Thiery's Corollary 3.2.8: the large components $D_q$ are cut into root pieces of bounded size, and each small non-maximal component $P_q$ becomes a pendant piece in the group of its bridge partner.
-- source:
--   Thiery, Approximation Algorithms for Independence Systems, PhD thesis (QMUL 2023), Corollary 3.2.8 and Eq. (3.1); Tong and Xu, arXiv:2610.10036v1, proof of Theorem 4.8 (pp. 21–22)

import Definitions.hex_8b.hex_28.Def_WeightedThreeSetPacking_Main_NonfinalGroup

namespace WeightedThreeSetPacking.Main
open scoped BigOperators

theorem nonfinal_decomposition {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hparameters : FixedParameters D) :
    ∃ groups : Finset (Finset V),
      (∀ G ∈ groups, ∀ G' ∈ groups, G ≠ G' → Disjoint G G') ∧
      groups.biUnion id = layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3 ∧
      ∀ G ∈ groups, NonfinalGroup D G := by sorry

end WeightedThreeSetPacking.Main
