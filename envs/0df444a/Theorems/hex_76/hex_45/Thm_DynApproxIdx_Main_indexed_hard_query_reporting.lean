-- Prove2me | Theorems.hex_76.hex_45.Thm_DynApproxIdx_Main_indexed_hard_query_reporting
-- name    : DynApproxIdx.Main.indexed_hard_query_reporting
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:30:58.19778+00:00
-- url     : https://prove2.me/theorems/76457f97-b421-5cea-b198-bc062648ef79
-- title:
--   Complete hard-pattern reporting using the global index and local fringe reconstruction
-- statement:
--   After one native pattern partition and one global seed array, every interval test, including inside output-sensitive bisection, computes its local anchors from the indexed global rows. All true positions are returned once, using at most 1+2 times the dyadic height times the output size interval tests.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_b1.hex_d9.Def_DynApproxIdx_Main_IndexedStartReporting

namespace DynApproxIdx.Main

open DynApproxIdx.Main.AnchorRect DynApproxIdx.Main.ReportingIntervals DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.IndexedStartReporting PMEdits.Main

theorem indexed_hard_query_reporting (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        ∀ (names : List ParseSymbol), (∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names) →
          (∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) →
        let p:=layer v
        let globalTrace:=AnchorRect.trace κ k v P T p (TL v) alpha reach
        let keys:=seedArray globalTrace
        let cuts:=splitWords p alpha
        let A:=encode names (build (P.map ParseSymbol.letter) ops)
        let B:=encode names (build (T.map ParseSymbol.letter) ops)
        let letters:=T.map ParseSymbol.letter
        let rounds:=ops.take v
        let top:=topLayer letters rounds
        let rows:=(build letters rounds).rows
        let runRow:=makeRow .runs top
        ∀ (tree : RowSeq) (widthOf : ParseSymbol→ℕ), Sound operations tree →
          flatten tree=(parseRuns top).map packed → (∀ x,widthOf x=x.spell.length) →
          (∀ lo hi, lo≤hi → hi≤T.length →
            (topLayer (layerSlice letters lo (min T.length (hi+(P.length-k)))) ops).length≤1) →
          let test:=interval κ A B P.length T.length keys cuts tree rows runRow rounds widthOf alpha reach k
          let output:=bisect test (Nat.clog 2 (T.length+1)) 0 (T.length+1)
          (∀ lo hi,lo≤hi → hi≤T.length → (test lo hi=true ↔ ∃ x∈queryPositions k P T κ,lo≤x ∧ x≤hi)) ∧
          output.1.Nodup ∧ (∀ x,x∈output.1 ↔ x∈queryPositions k P T κ) ∧
          output.2≤1+2*Nat.clog 2 (T.length+1)*output.1.length := by sorry

end DynApproxIdx.Main
