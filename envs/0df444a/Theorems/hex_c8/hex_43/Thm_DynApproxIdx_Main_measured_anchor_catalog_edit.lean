-- Prove2me | Theorems.hex_c8.hex_43.Thm_DynApproxIdx_Main_measured_anchor_catalog_edit
-- name    : DynApproxIdx.Main.measured_anchor_catalog_edit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:39:38.303593+00:00
-- url     : https://prove2.me/theorems/c843744b-8b49-503d-8863-905cb742218e
-- title:
--   Concrete measured run-index update for each text edit
-- statement:
--   Using the measured recompression patch, update the balanced numeric run index and extract exactly the changed dictionary entries as raw-letter slices; the unmodified entries can keep their existing dictionary records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_3e.hex_45.Def_DynApproxIdx_Main_MeasuredAnchorCatalogEdit

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.AnchorPatchCoordinates DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.MeasuredAnchorCatalogEdit

theorem measured_anchor_catalog_edit (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map packed)
    (widths : ∀ x,width x=x.spell.length) :
    let full:=layers++[(.runs,runTree)]
    let passes:=layers.map Prod.fst
    let u:=topLayer (T.map ParseSymbol.letter) passes
    let v:=topLayer ((o.apply T).map ParseSymbol.letter) passes
    let n:=(parseRuns u).length
    let maxRows:=2*layers.length+3
    let result:=step full o tree width alpha reach
    represents result.layers ((o.apply T).map ParseSymbol.letter) ∧ result.layers.map Prod.fst=full.map Prod.fst ∧
    Sound operations result.tree ∧ flatten result.tree=(parseRuns v).map packed ∧
    result.patch.old.length≤ maxRows ∧ result.patch.new.length≤ maxRows ∧
    (∃ head tail : List Entry, catalog u alpha reach=head++result.removed.map (Span.entry T)++tail ∧
      catalog v alpha reach=head++result.inserted.map (Span.entry (o.apply T))++tail) ∧
    result.removed.length≤(maxRows+2*reach)*(2*(alpha+1)) ∧ result.inserted.length≤(maxRows+2*reach)*(2*(alpha+1)) ∧
    result.oldCost≤(maxRows+2*reach)*(3*(height tree+1)) ∧ result.newCost≤(maxRows+2*reach)*(3*(height result.tree+1)) ∧
    result.indexCost≤8*(Nat.clog 2 (n+1)+1)^2+(maxRows+2)*(Nat.clog 2 (n+maxRows+1)+1) := by sorry

end DynApproxIdx.Main
