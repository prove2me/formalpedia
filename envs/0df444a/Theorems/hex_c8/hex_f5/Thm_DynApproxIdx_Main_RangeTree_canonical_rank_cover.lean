-- Prove2me | Theorems.hex_c8.hex_f5.Thm_DynApproxIdx_Main_RangeTree_canonical_rank_cover
-- name    : DynApproxIdx.Main.RangeTree.canonical_rank_cover
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:03:24.222614+00:00
-- url     : https://prove2.me/theorems/c8f56b1a-42ab-5022-a042-2becc29d6a09
-- title:
--   A half-open rank interval has an exact dyadic cover with at most two nodes per level
-- statement:
--   At level $l$, consider a half-open interval $[u,v)$ of block indices with $v<2^f$. Repeatedly detach unpaired endpoints and pass the paired interior to its parents, for at most $f$ levels. The list $A$ of detached nodes satisfies
--   $$|A|\le 2f,\qquad \#\{N\in A:r\in N\}=\mathbf 1_{[u,v)}(\lfloor r/2^l\rfloor)$$
--   for every rank $r$. Each node at level $j$ with index $b$ represents ranks in $[b2^j,(b+1)2^j)$. The multiplicity formula gives disjointness and coverage together, including empty and reversed intervals.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf Component of the balanced two-level range-tree construction, specialized to a dyadic primary tree and threaded secondary catalogs.

import Definitions.hex_2f.hex_3b.Def_DynApproxIdx_Main_RangeTreeRAM

namespace DynApproxIdx.Main.RangeTree
open DynBrooks

theorem canonical_rank_cover :
    ∀ fuel l lo hi : ℕ, hi < 2 ^ fuel →
    (cover fuel l lo hi).length ≤ 2 * fuel ∧
    ∀ rank : ℕ, (cover fuel l lo hi).countP (containsRank rank) =
      if lo ≤ rank / 2^l ∧ rank / 2^l < hi then 1 else 0 := by sorry

end DynApproxIdx.Main.RangeTree
