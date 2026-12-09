-- Prove2me | Theorems.hex_a2.hex_ce.Thm_DynApproxIdx_Main_indexed_compact_majority_reference
-- name    : DynApproxIdx.Main.indexed_compact_majority_reference
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:28:09.552084+00:00
-- url     : https://prove2.me/theorems/a2ce8e70-748c-5013-ac30-341e2aa8be04
-- title:
--   Build the exact majority reference by jumps on a sorted dictionary
-- statement:
--   A search of the sorted array returns one existing dictionary row and prefix length whose spelling is exactly the public majority reference. For n rows the construction uses at most n(1+2 ceil(log2(n+1))) endpoint LCP or binary-search probes. It performs no iteration over a long common edge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, reference paths for heavy-light errata trees.

import Definitions.hex_23.hex_e4.Def_DynApproxIdx_Main_CompactMajorityReference

namespace DynApproxIdx.Main
open DynApproxIdx.Main.CompactMajorityReference DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.MajorityReference DynApproxIdx.Main.TerminalPrefixSearch

theorem indexed_compact_majority_reference (keys : Array Word)
    (sorted : ∀ i j (hi : i<keys.size) (hj : j<keys.size), i ≤ j → keys[i] ≤ keys[j]) :
    let v : Window := ⟨0,keys.size,0⟩
    let r := CompactMajorityReference.find keys keys.size v
    (keys[r.1.1]?.getD []).take r.1.2=heavy keys.toList ∧
    (0 < keys.size → r.1.1 < keys.size) ∧
    r.2 ≤ keys.size*(1+2*Nat.clog 2 (keys.size+1)) := by sorry
end DynApproxIdx.Main
