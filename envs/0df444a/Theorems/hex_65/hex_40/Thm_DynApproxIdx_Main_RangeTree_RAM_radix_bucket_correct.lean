-- Prove2me | Theorems.hex_65.hex_40.Thm_DynApproxIdx_Main_RangeTree_RAM_radix_bucket_correct
-- name    : DynApproxIdx.Main.RangeTree.RAM.radix_bucket_correct
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:11:18.81972+00:00
-- url     : https://prove2.me/theorems/65404471-2d65-54b8-a7a2-1113499ddf1f
-- title:
--   Node buckets of the compressed y-order are exactly the secondary search trees
-- statement:
--   Sort all original identifiers stably by y-coordinate, breaking ties by primary x-rank. For a node at level $l$ and index $b$, distribute each identifier of x-rank $r$ to the integer bucket indexed by $\lfloor r/2^l\rfloor$. The sequence deposited in bucket $b$ equals the stable y-sort of that node’s x-rank interval, including a truncated final interval.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_68.hex_f4.Def_DynApproxIdx_Main_RadixRangeTree

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem radix_bucket_correct : ∀ (pts : Points) (l b : ℕ), ((Radix.yStream pts).filter (fun i => decide (Radix.bucketID pts l i = b))) = catalog pts l b := by sorry
end DynApproxIdx.Main.RangeTree.RAM
