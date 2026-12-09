-- Prove2me | Theorems.hex_ab.hex_1e.Thm_DynApproxIdx_Main_indexed_errata_slice_lce
-- name    : DynApproxIdx.Main.indexed_errata_slice_lce
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:18:24.070756+00:00
-- url     : https://prove2.me/theorems/ab1e086a-02fd-51a6-8847-a80b77f5ec8d
-- title:
--   Compare two edited strings through their original indexed slices
-- statement:
--   A scan of any two valid lists of slices returns the exact LCP of their concatenations. It calls the constructive integer-key suffix comparator on the base documents at most the sum of the two slice counts. This includes empty and zero-length slices.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 8, comparison operations for the modified patterns and dictionary strings of an errata tree.

import Definitions.hex_7b.hex_71.Def_DynApproxIdx_Main_ErrataSliceLCE

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataSliceLCE DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE

theorem indexed_errata_slice_lce (base : ℕ → Word) (ops : List FragmentPass) (names : List ParseSymbol)
    (coverage : ∀ i, ∀ s∈symbols (build ((base i).map ParseSymbol.letter) ops), s∈names)
    (a b : List Slice) (va : ∀ x∈a,valid base x) (vb : ∀ y∈b,valid base y) :
    let idx := indexOf ops names base
    let cmp := compareAt idx (fun i => (base i).length)
    let answer := scan cmp (a.length+b.length) a b
    answer.1=lcp (spell base a) (spell base b) ∧ answer.2 ≤ a.length+b.length := by sorry
end DynApproxIdx.Main
