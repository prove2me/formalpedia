-- Prove2me | Theorems.hex_54.hex_39.Thm_Erdos81_chordal_clique_partition_high_min_degree
-- name    : Erdos81.chordal_clique_partition_high_min_degree
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T10:32:37.986948+00:00
-- url     : https://prove2.me/theorems/54398dba-704c-4355-906f-e37528929cc2
-- title:
--   Sharp clique-partition upper bound for chordal graphs of minimum degree at least n/3
-- statement:
--   There is an absolute threshold $N$ such that, for every $n\ge N$, every chordal graph on $n$ vertices with minimum degree at least $n/3$ admits an exact edge partition into at most $n(n+1)/6$ cliques. The number of pieces is integral, so the bound can equivalently be rounded down.
-- source:
--   Obinna Okechukwu, Clique partitions and bounded simplicial defect, https://arxiv.org/abs/2609.20871, Proposition 5.4 (p. 17), specialized to s=0. The threshold follows by ruling out an unbounded sequence of counterexamples. The deletion reduction follows the argument in Section 5.4 (p. 19).

import Definitions.hex_2e.hex_7d.Def_erdos81_clique_partitions
import Mathlib.Data.Set.Card

namespace Erdos81

theorem chordal_clique_partition_high_min_degree :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      IsChordal G →
      (∀ v : Fin n, (n : ℝ) / 3 ≤ ((G.neighborSet v).ncard : ℝ)) →
      HasCliquePartitionAtMost G ((n : ℝ) * ((n : ℝ) + 1) / 6) := by sorry

end Erdos81
