-- Prove2me | Theorems.hex_c2.hex_95.Thm_DynApproxIdx_Main_recursive_errata_terminal_queries
-- name    : DynApproxIdx.Main.recursive_errata_terminal_queries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:10:26.341818+00:00
-- url     : https://prove2.me/theorems/c295474a-945a-5bdb-9a67-c8db41eb8cfc
-- title:
--   Recursive grouped dictionary queries report exact terminal slices for prefix edit distance
-- statement:
--   An explicit recursively grouped prefix-edit query returns a list of half-open terminal rank intervals. An identifier appears in their projected output exactly when a dictionary entry with that identifier has a prefix within the given edit distance. For a unique identifier its multiplicity is at most 3^k. For arbitrary repeated identifiers it is at most their input multiplicity times 3^k. This theorem concerns semantic correctness and output multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 (terminal-range correctness and multiplicity for edits).

import Definitions.hex_08.hex_90.Def_DynApproxIdx_Main_ErrataTerminalQueries

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataQueries PMEdits.Main

theorem recursive_errata_terminal_queries (k : ℕ) (p : Word) (db : List Entry) (id : ℕ) :
    let out := (locate k p db).flatMap output
    (id∈out ↔ ∃ s, (id,s)∈db ∧ ∃ t ≤ s.length, ed p (s.take t) ≤ k) ∧
    out.count id = tally (reports k p) id db ∧
    out.count id ≤ (db.map Prod.fst).count id * 3^k := by sorry
end DynApproxIdx.Main
