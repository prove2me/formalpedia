-- Prove2me | Theorems.hex_76.hex_72.Thm_DynApproxIdx_Main_indexed_anchor_patch_coordinates
-- name    : DynApproxIdx.Main.indexed_anchor_patch_coordinates
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:33:38.574165+00:00
-- url     : https://prove2.me/theorems/76720c74-ab42-5531-8bba-5d54f0c3ba7c
-- title:
--   Exact global anchor catalogue updates by bounded raw-coordinate reads
-- statement:
--   For an actual run replacement these read-only scans give the entire affected dictionary entries on each side as physical substring references. All prefix and suffix entries are identical, and the number of row probes and emitted anchors are explicitly bounded.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_64.hex_b9.Def_DynApproxIdx_Main_AnchorPatchCoordinates

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.AnchorPatchCoordinates

theorem indexed_anchor_patch_coordinates (alpha reach : ℕ) (u v : List ParseSymbol) (before after : RowSeq)
    (leftReady : Sound operations before) (rightReady : Sound operations after)
    (leftRows : flatten before=(parseRuns u).map packed) (rightRows : flatten after=(parseRuns v).map packed)
    (start oldCount newCount : ℕ)
    (patch : ∃ (p a b s : Rows), p.length=start ∧ a.length=oldCount ∧ b.length=newCount ∧
      parseRuns u=p++a++s ∧ parseRuns v=p++b++s) :
    let old:=band before start oldCount alpha reach
    let new:=band after start newCount alpha reach
    ∃ commonP commonS : List Entry,
      catalog u alpha reach=commonP++old.1.map (Span.entry (fragmentSpelling u))++commonS ∧
      catalog v alpha reach=commonP++new.1.map (Span.entry (fragmentSpelling v))++commonS ∧
      old.1.length≤(oldCount+2*reach)*(2*(alpha+1)) ∧ new.1.length≤(newCount+2*reach)*(2*(alpha+1)) ∧
      old.2≤(oldCount+2*reach)*(3*(height before+1)) ∧ new.2≤(newCount+2*reach)*(3*(height after+1)) := by sorry

end DynApproxIdx.Main
