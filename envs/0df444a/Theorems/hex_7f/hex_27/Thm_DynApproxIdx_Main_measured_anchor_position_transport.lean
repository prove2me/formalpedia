-- Prove2me | Theorems.hex_7f.hex_27.Thm_DynApproxIdx_Main_measured_anchor_position_transport
-- name    : DynApproxIdx.Main.measured_anchor_position_transport
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:37:44.816321+00:00
-- url     : https://prove2.me/theorems/7f27c9a2-d8e7-59c0-a7f5-74a6b8530a6f
-- title:
--   Correct stable anchor coordinates across actual dynamic text edits
-- statement:
--   The old global run tree locates a single cutoff for each measured edit. Every surviving run child stays at the same frozen dictionary rank after its exact physical coordinate has been translated.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_32.hex_9d.Def_DynApproxIdx_Main_MeasuredAnchorPositionTransport

namespace DynApproxIdx.Main

open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.AnchorCatalog DynApproxIdx.Main.LocalParseSplice DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.MeasuredAnchorCatalogEdit DynApproxIdx.Main.MeasuredAnchorPositionTransport DynApproxIdx.Main.FrozenAnchorCoordinates

theorem measured_anchor_position_transport (T : List ℕ) (o : Op) (valid : o.Valid T) (layers : List Layer)
    (runTree : Seq ParseSymbol MeasuredParseEndpoints.Info)
    (live : represents (layers++[(.runs,runTree)]) (T.map ParseSymbol.letter))
    (tree : RowSeq) (width : ParseSymbol → ℕ) (alpha reach : ℕ) (ok : Sound IndexedAnchorRows.operations tree)
    (source : flatten tree=(parseRuns (topLayer (T.map ParseSymbol.letter) (layers.map Prod.fst))).map packed) :
    let full:=layers++[(.runs,runTree)]
    let passes:=layers.map Prod.fst
    let u:=topLayer (T.map ParseSymbol.letter) passes
    let v:=topLayer ((o.apply T).map ParseSymbol.letter) passes
    let result:=step full o tree width alpha reach
    let pivot:=(AnchorPatchCoordinates.origin tree result.patch.start).1
    let edits:=motion o pivot
    (∃ pre old new tail : Rows, pre.length=result.patch.start ∧ old.length=result.patch.old.length ∧ new.length=result.patch.new.length ∧
      parseRuns u=pre++old++tail ∧ parseRuns v=pre++new++tail ∧ pivot=rowVolume pre ∧
      (∀ a row b, pre=a++row::b → ∀ j<row.2, moved edits (rawCenter a row j)=rawCenter a row j) ∧
      (∀ a row b, tail=a++row::b → ∀ j<row.2,
        moved edits (rawCenter (pre++old++a) row j)=rawCenter (pre++new++a) row j)) ∧
    ∀ frozen : Store, Sound FrozenAnchorCoordinates.operations frozen →
      let old:=observed 0 (flatten frozen)
      let z:=shifts frozen edits
      Sound FrozenAnchorCoordinates.operations z.1 ∧ z.2≤levels frozen+1 ∧
      ∀ id (valid : id<old.length), (FrozenAnchorCoordinates.read z.1 id).1=(moved edits old[id].1,old[id].2) ∧
        (FrozenAnchorCoordinates.read z.1 id).2=levels frozen+1 := by sorry

end DynApproxIdx.Main
