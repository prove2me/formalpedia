-- Prove2me | Theorems.hex_c0.hex_80.Thm_DynApproxIdx_Main_native_multi_piece_catalog_comparison
-- name    : DynApproxIdx.Main.native_multi_piece_catalog_comparison
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T08:07:02.745568+00:00
-- url     : https://prove2.me/theorems/c0800f72-bae6-57aa-8d0d-3f0e9774d559
-- title:
--   Compare two complete edited catalog keys in linear many bounded piece probes
-- statement:
--   Two vectors of literal text slices describe the compared keys in forward or reverse order. The native RAM returns their longest common prefix and the exact predicate needed for either endpoint of a sorted prefix range. If a single cursor step costs at most B and the vectors have p and q entries, execution uses at most 16+(B+4)(p+q) abstract commands. It preserves the input catalog descriptors, external streams, and other caller-owned memory and admits an explicit linked word-machine execution.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_a1.hex_02.Def_DynApproxIdx_Main_CatalogComparisonTrace

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeRopePrefix DynApproxIdx.Main.CatalogComparisonTrace

theorem native_multi_piece_catalog_comparison (back strict:Bool) (ps ks:List Slice) (g h q σ ba bb bound depth:ℕ)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState)
    (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+11<cap σ) (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+12 ≤ h ∨ h+6 ≤ g)
    (ph:s.mem 31=h) (dep:s.mem 18=depth) (scratchptr:s.mem 37=q) (size:depth<cap σ)
    (ca:Catalog back (cap σ) q ba ps s.mem) (cb:Catalog back (cap σ) q bb ks s.mem)
    (dirs:∀x∈ps,∀y∈ks,∃rs:List Round,rs.length=depth ∧ Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory
      (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs ∧
      ∀u ≤ x.size,∀v ≤ y.size,NativeCatalogProbes.work x y u v rs+12 ≤ bound)
    (pointer:s.mem 6=g) (pa:s.mem (g+0)=ba) (pn:s.mem (g+1)=ps.length)
    (ka:s.mem (g+2)=bb) (kn:s.mem (g+3)=ks.length)
    (len:s.mem (g+11)=(word back ps).length) (lengthFit:(word back ps).length<cap σ):
    ∃n t,BEval (cap σ) (NativeRopePrefix.run back strict) s n t ∧ n ≤ 16+(bound+4)*(ps.length+ks.length) ∧
      t.mem 23=lcp (word back ps) (word back ks) ∧ t.mem 22=(if testKey strict (word back ps) (word back ks) then 1 else 0) ∧
      t.input=s.input ∧ t.output=s.output ∧ (∀j,saved g h q j → t.mem j=s.mem j) ∧
      (∀i,i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=11 → t.mem (g+i)=s.mem (g+i)) ∧
      ∀ (width pc:ℕ) (st:Config width) (P:Program) (ω:ℕ→BitVec width),
        (8*((NativeRopePrefix.run back strict).degree+1))*Nat.clog 2 (σ+3) ≤ width → st.pc=pc → At P pc ((NativeRopePrefix.run back strict).emit.code pc) →
        Matches s (DynApproxIdx.Main.RangeTree.RAM.view st) → ∃ j,j ≤ ((NativeRopePrefix.run back strict).emit.size+2)*n ∧
          (DynBrooks.run P ω st j).pc=pc+(NativeRopePrefix.run back strict).emit.size ∧ Matches t (DynApproxIdx.Main.RangeTree.RAM.view (DynBrooks.run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (DynBrooks.run P ω st i)) ∧ ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
