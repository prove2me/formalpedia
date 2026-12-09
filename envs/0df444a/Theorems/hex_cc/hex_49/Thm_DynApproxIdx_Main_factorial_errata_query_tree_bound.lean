-- Prove2me | Theorems.hex_cc.hex_49.Thm_DynApproxIdx_Main_factorial_errata_query_tree_bound
-- name    : DynApproxIdx.Main.factorial_errata_query_tree_bound
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:45:32.757252+00:00
-- url     : https://prove2.me/theorems/cc49acc4-9ee8-56af-8707-981d56f9fce5
-- title:
--   Factorial bound on the actual recursive edit and substitution search trees
-- statement:
--   Every Hamming and edit prefix search returns at most as many terminal intervals as the number of its actual search and reporting jobs. For every dictionary and query, if both the error budget and the binary dictionary rank are at most L, the job count times k! is at most 108^k L^k. This count includes continuation nodes and whole-group reports, including on empty dictionaries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 and Corollary 6.10, query complexity.

import Definitions.hex_6e.hex_89.Def_DynApproxIdx_Main_ErrataQueryWork

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataQueries DynApproxIdx.Main.SubstitutionErrata DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.ErrataQueryWork

theorem factorial_errata_query_tree_bound (substitutions : Bool) (k : ℕ) (p : Word) (xs : List Entry) (L : ℕ)
    (hk : k≤L) (hL : rank xs.length ≤ L) :
    (if substitutions then locateH k p xs else locate k p xs).length ≤ jobs substitutions k p xs ∧
    jobs substitutions k p xs ≤ bound k (rank xs.length) ∧
    jobs substitutions k p xs * k.factorial ≤ 108^k*L^k := by sorry
end DynApproxIdx.Main
