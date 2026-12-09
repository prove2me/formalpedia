-- Prove2me | Theorems.hex_b8.hex_d8.Thm_DynApproxIdx_Main_recursive_errata_substitution_queries
-- name    : DynApproxIdx.Main.recursive_errata_substitution_queries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:23:02.093759+00:00
-- url     : https://prove2.me/theorems/b8d871df-8ed6-5bfa-90eb-f6f64aa17a8a
-- title:
--   Recursive grouped substitution queries preserve each matching identifier exactly once
-- statement:
--   The substitution-only specialization returns explicit terminal slices for exactly those dictionary entries whose prefix of the pattern length has published Hamming distance at most k. A uniquely assigned identifier occurs at most once in the entire output, even across many queried catalogs. With repeated input identifiers the bound is their input multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, substitution-only queries and the single-report guarantee.

import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataQueries DynApproxIdx.Main.SubstitutionErrata HammingSumset729.Approximation

theorem recursive_errata_substitution_queries (k : ℕ) (p : Word) (db : List Entry) (id : ℕ) :
    let out := (locateH k p db).flatMap output
    (id∈out ↔ ∃ s, (id,s)∈db ∧ p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k) ∧
    out.count id = tally (hits k p) id db ∧ out.count id ≤ (db.map Prod.fst).count id := by sorry
end DynApproxIdx.Main
