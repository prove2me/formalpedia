-- Prove2me | Theorems.hex_ac.hex_a7.Thm_DynApproxIdx_Main_located_anchor_catalog_surgery
-- name    : DynApproxIdx.Main.located_anchor_catalog_surgery
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:39:55.08195+00:00
-- url     : https://prove2.me/theorems/aca74184-914d-537a-9537-62276aa61e60
-- title:
--   Simultaneous transport of the actual anchor words, stable coordinates, and dictionary updates
-- statement:
--   A real measured text edit splits the complete ordered physical catalogue into preserved prefix, its exactly enumerated deletions, and preserved suffix. The new catalogue is the same preserved prefix and the transported suffix surrounding the exactly enumerated insertions. This identifies the changed frozen dictionary records with their precise current coordinates.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_03.hex_93.Def_DynApproxIdx_Main_LocatedAnchorCatalog

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.LocatedAnchorCatalog DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.MeasuredAnchorCatalogEdit DynApproxIdx.Main.MeasuredAnchorPositionTransport

theorem located_anchor_catalog_surgery (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map packed)
    (widths : ∀ x,width x=x.spell.length) :
    let full:=layers++[(.runs,runTree)]
    let result:=step full o tree width alpha reach
    let pivot:=(AnchorPatchCoordinates.origin tree result.patch.start).1
    let edits:=motion o pivot
    ∃ head tail : List Located,
      snapshot tree T alpha reach=head++result.removed.map (render T)++tail ∧
      snapshot result.tree (o.apply T) alpha reach=head.map (drift edits)++result.inserted.map (render (o.apply T))++tail.map (drift edits) ∧
      ((snapshot tree T alpha reach).map Prod.fst).Pairwise (·<·) ∧
      ((snapshot result.tree (o.apply T) alpha reach).map Prod.fst).Pairwise (·<·) := by sorry

end DynApproxIdx.Main
