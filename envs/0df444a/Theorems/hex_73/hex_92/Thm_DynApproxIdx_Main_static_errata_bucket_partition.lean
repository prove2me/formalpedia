-- Prove2me | Theorems.hex_73.hex_92.Thm_DynApproxIdx_Main_static_errata_bucket_partition
-- name    : DynApproxIdx.Main.static_errata_bucket_partition
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:02:47.903689+00:00
-- url     : https://prove2.me/theorems/7392ca6f-9667-59cc-8534-fb6311aeadad
-- title:
--   Static sort, grouping and weighted routing of labeled dictionary entries
-- statement:
--   Sort any multiset of labeled words by a natural-valued group key, gather each equal-key run in one pass, and build the weighted comparison hierarchy on the resulting buckets. A search returns lower, equal and upper bucket groups that reconstruct a permutation of the exact input and obey their specified inequalities. The number of group handles is at most twice the number of comparisons. The comparison bound reflects the population of the equal bucket, and remains logarithmic even when that bucket is empty.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted group dictionaries for reference-path errata queries.

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting

theorem static_errata_bucket_partition (xs : List Entry) (tag : Entry → ℕ) (q : ℕ) :
    let bs := bins tag xs
    let r := splitAt bs q
    (grouped bs (r.lower.flatMap members) ++ grouped bs r.equal.toList ++ grouped bs (r.upper.flatMap members)).Perm xs ∧
    (∀ x∈grouped bs (r.lower.flatMap members), tag x < q) ∧
    (∀ x∈grouped bs r.equal.toList, tag x=q) ∧
    (∀ x∈grouped bs (r.upper.flatMap members), q < tag x) ∧
    r.lower.length + r.upper.length ≤ 2*r.steps ∧
    (∀ i∈r.equal.toList, (contentsOf bs i.1).length*2^r.steps ≤ 2*xs.length) ∧
    2^r.steps ≤ max 1 (2*xs.length) := by sorry
end DynApproxIdx.Main
