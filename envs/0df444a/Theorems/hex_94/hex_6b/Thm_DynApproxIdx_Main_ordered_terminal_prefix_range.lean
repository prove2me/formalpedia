-- Prove2me | Theorems.hex_94.hex_6b.Thm_DynApproxIdx_Main_ordered_terminal_prefix_range
-- name    : DynApproxIdx.Main.ordered_terminal_prefix_range
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:48:16.18181+00:00
-- url     : https://prove2.me/theorems/946b6683-3e78-5a4e-834c-f697b6d828c7
-- title:
--   Exact dictionary prefix reporting by two logarithmic terminal searches
-- statement:
--   For a lexicographically sorted sequence of terminal words that may contain duplicates, two binary searches return a half-open rank interval containing exactly the words having the query as a prefix. Both endpoints may equal the array length, every probed rank is valid, and the total number of longest-common-prefix queries is at most twice the ceiling logarithm of one plus the number of terminals.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, footnote 8 (lexicographically ordered terminal searches using LCP).

import Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch

namespace DynApproxIdx.Main
open DynApproxIdx.Main.TerminalPrefixSearch

theorem ordered_terminal_prefix_range (p : List ℕ) (keys : List (List ℕ))
    (sorted : ∀ i j (hi : i<keys.length) (hj : j<keys.length), i ≤ j → keys[i] ≤ keys[j]) :
    let lo := run false p keys
    let hi := run true p keys
    lo.1  ≤  hi.1 ∧ hi.1  ≤  keys.length ∧
    (∀ i (valid : i < keys.length), (lo.1  ≤  i ∧ i < hi.1) ↔ p <+: keys[i]) ∧
    lo.2.length + hi.2.length  ≤  2*Nat.clog 2 (keys.length+1) ∧
    ∀ i ∈ lo.2 ++ hi.2, i < keys.length := by sorry
end DynApproxIdx.Main
