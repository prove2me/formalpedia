-- Prove2me | Theorems.hex_62.hex_79.Thm_DynApproxIdx_Main_persistent_substring_edge_index
-- name    : DynApproxIdx.Main.persistent_substring_edge_index
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:27:22.828685+00:00
-- url     : https://prove2.me/theorems/627903c5-7509-58ac-a7fa-ff732c5c046f
-- title:
--   A logarithmic-spine algorithm for the physical edge anchors of any indexed fragment
-- statement:
--   Every bounded edge position equals its true raw coordinate inside the local parse. Across a depth-h parse this uses quadratic fringe input, two logarithmic-squared splits, at most 2h+2 logarithmic joins and a logarithmic descent for each edge row.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ed.hex_94.Def_DynApproxIdx_Main_SubstringAnchorIndex

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.SubstringAnchorIndex DynApproxIdx.Main.ClippedAnchor

theorem persistent_substring_edge_index (w : List ParseSymbol) (ops : List FragmentPass) (l r alpha reach : ℕ)
    (order : l≤r) (bound : r≤w.length) (tree : RowSeq) (width : ParseSymbol→ℕ)
    (ready : Sound operations tree) (source : flatten tree=(parseRuns (topLayer w ops)).map packed)
    (widths : ∀ x,width x=x.spell.length) :
    let top:=topLayer w ops
    let n:=(parseRuns top).length
    let h:=ops.length
    let buffer:=2*(h+1)
    let path:=Nat.clog 2 (n+buffer+1)+1
    let data:=edgeQuery tree (build w ops).rows (makeRow .runs top) ops width l r alpha reach
    data.1=centers (topLayer (layerSlice w l r) ops) h alpha reach ∧
    data.2.1≤(h+1)*(h+4) ∧
    data.2.2.1≤8*(Nat.clog 2 (n+1)+1)^2+buffer*path ∧
    data.2.2.2≤(2*(h+reach+1))*path := by sorry

end DynApproxIdx.Main
