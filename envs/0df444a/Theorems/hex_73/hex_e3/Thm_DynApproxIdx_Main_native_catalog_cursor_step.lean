-- Prove2me | Theorems.hex_73.hex_e3.Thm_DynApproxIdx_Main_native_catalog_cursor_step
-- name    : DynApproxIdx.Main.native_catalog_cursor_step
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T07:57:22.839823+00:00
-- url     : https://prove2.me/theorems/73e35a7b-41b3-56a7-bd68-048f9020abb0
-- title:
--   Advance the two physical cursors of an edited-key prefix comparison
-- statement:
--   Select the six-word descriptors by cursor ordinal, compare the unconsumed portions in either direction, and update the two cursors, common length, and stopping flag in twelve persistent RAM words. Each step costs one bounded slice comparison plus at most twelve instructions in the abstract RAM semantics.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_44.hex_3a.Def_DynApproxIdx_Main_NativeRopePrefix

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeRopePrefix

theorem native_catalog_cursor_step (back strict:Bool) (x y:Slice) (g h q σ:ℕ) (rs:List Round)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (w:Work)
    (st:Stored g s w) (fit:bounded (cap σ) w)
    (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+11<cap σ) (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+12 ≤ h ∨ h+6 ≤ g)
    (pa:128 ≤ w.mem 0) (pb:128 ≤ w.mem 2) (af:w.mem 0+6*w.mem 4+5<q) (bf:w.mem 2+6*w.mem 6+5<q)
    (ph:s.mem 31=h) (dep:s.mem 18=rs.length) (scratchptr:s.mem 37=q) (size:rs.length<cap σ)
    (da:atSlice s.mem (w.mem 0+6*w.mem 4) x) (db:atSlice s.mem (w.mem 2+6*w.mem 6) y)
    (fa:∀i∈words x,i<cap σ) (fb:∀i∈words y,i<cap σ)
    (hx:endpoint back x.doc.word.length x.start x.size) (hy:endpoint back y.doc.word.length y.start y.size)
    (ux:w.mem 5 ≤ x.size) (uy:w.mem 7 ≤ y.size)
    (A:Source (cap σ) q x.doc s.mem) (B:Source (cap σ) q y.doc s.mem)
    (directory:Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs):
    let a:=(NativeCatalogSlice.view back x).drop (w.mem 5)
    let b:=(NativeCatalogSlice.view back y).drop (w.mem 7)
    let d:=lcp a b
    let bit:=if testKey strict a b then 1 else 0
    ∃n t,BEval (cap σ) (checkPair back strict) s n t ∧ n ≤ NativeCatalogProbes.work x y (w.mem 5) (w.mem 7) rs+12 ∧
      Stored g t (w.next (x.size-w.mem 5) (y.size-w.mem 7) d bit) ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀j,saved g h q j → t.mem j=s.mem j := by sorry
end DynApproxIdx.Main
