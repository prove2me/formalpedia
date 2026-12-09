-- Prove2me | Theorems.hex_d3.hex_76.Thm_DynApproxIdx_Main_amortize_batched_errata_queries
-- name    : DynApproxIdx.Main.amortize_batched_errata_queries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:42:52.339999+00:00
-- url     : https://prove2.me/theorems/d3764f33-925d-5e56-b690-4e9e62151ee5
-- title:
--   Amortized work at every actual edit or substitution search node
-- statement:
--   Each batched edit or Hamming search emits at most one unchanged-budget child. For every monotone per-rank work function the sum charged to all other actual calls is at most twelve copies of the rank interval from the child to the original dictionary, allowing a two-rank shift. The unchanged-budget children are identical for the two searches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted edit and substitution search.

import Definitions.hex_9d.hex_91.Def_DynApproxIdx_Main_ErrataSpine

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.ErrataSpine

theorem amortize_batched_errata_queries (substitutions : Bool) (F : ℕ → ℕ) (mon : Monotone F) (r p : Word) (xs : List Entry) :
    let cs := requestsFor substitutions r p xs
    (cs.filterMap continuing).length ≤ 1 ∧ childSize cs ≤ xs.length ∧
    work F cs ≤ 12*allowance F xs.length (childSize cs) ∧
    cs.filterMap continuing = (batch r p xs).filterMap continuing := by sorry
end DynApproxIdx.Main
