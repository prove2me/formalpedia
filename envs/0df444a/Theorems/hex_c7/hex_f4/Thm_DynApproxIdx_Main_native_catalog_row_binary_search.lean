-- Prove2me | Theorems.hex_c7.hex_f4.Thm_DynApproxIdx_Main_native_catalog_row_binary_search
-- name    : DynApproxIdx.Main.native_catalog_row_binary_search
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T08:11:23.388959+00:00
-- url     : https://prove2.me/theorems/c7f4cf64-7674-50ef-93a6-e766ae1cc8b4
-- title:
--   Execute either terminal prefix-bound search in a physical catalog of edited keys
-- statement:
--   A directory stores the address and piece count of every dictionary key. Starting at any subinterval, the machine selects each midpoint row and compares its slice sequence against the fixed pattern. It returns the exact lower or upper prefix endpoint, has a logarithmic bound on the number of row comparisons, preserves the pattern and directory between comparisons, and links to the bit-vector RAM.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Appendix B, reading a pair of components of the edited keys in the errata dictionaries.

import Definitions.hex_b0.hex_87.Def_DynApproxIdx_Main_NativeCatalogLookup

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeCatalogSlice DynApproxIdx.Main.NativeAnchorKeyCompare DynApproxIdx.Main.NativeLiteralSliceEqual DynApproxIdx.Main.NativeCatalogProbes DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.NativeRopePrefix DynApproxIdx.Main.CatalogComparisonTrace DynApproxIdx.Main.NativeCatalogLookup

theorem native_catalog_row_binary_search (back strict:Bool) (ps:List Slice) (rows:List Row) (g h q σ ba dir bound maxParts depth lo width:ℕ)
    (name:ParseSymbol→ℕ) (inv:ℕ→ParseSymbol) (s:NatState) (ql:128 ≤ q) (workspace:q+19 ≤ g) (gf:g+12<cap σ)
    (header:q+19 ≤ h) (hf:h+5<cap σ) (apart:g+13 ≤ h ∨ h+6 ≤ g) (dl:128 ≤ dir) (dh:dir+2*rows.length ≤ q)
    (ph:s.mem 31=h) (dep:s.mem 18=depth) (scratchptr:s.mem 37=q) (size:depth<cap σ)
    (ca:Catalog back (cap σ) q ba ps s.mem) (index:rowsAt dir rows s.mem)
    (keys:∀r∈rows,Catalog back (cap σ) q r.base r.parts s.mem ∧ r.parts.length ≤ maxParts)
    (dirs:∀r∈rows,∀x∈ps,∀y∈r.parts,∃rs:List Round,rs.length=depth ∧ Directory (cap σ) q x.tag y.tag name inv s.mem x.directory y.directory
      (x.doc.word.map ParseSymbol.letter) (y.doc.word.map ParseSymbol.letter) rs ∧
      ∀u ≤ x.size,∀v ≤ y.size,NativeCatalogProbes.work x y u v rs+12 ≤ bound)
    (pointer:s.mem 6=g) (pa:s.mem (g+0)=ba) (pn:s.mem (g+1)=ps.length)
    (len:s.mem (g+11)=(NativeRopePrefix.word back ps).length) (lengthFit:(NativeRopePrefix.word back ps).length<cap σ)
    (table:s.mem (g+12)=dir) (low:s.mem 60=lo) (widthReg:s.mem 61=width) (edge:lo+width ≤ rows.length):
    let ans:=TerminalPrefixSearch.seek (Nat.clog 2 (width+1)) lo width (depthQuery strict back ps rows)
    ∃n v,BEval (cap σ) (search back strict) s n v ∧ n ≤ 1+(24+(bound+4)*(ps.length+maxParts))*ans.2.length ∧ ans.2.length ≤ Nat.clog 2 (width+1) ∧
      v.mem 60=ans.1 ∧ v.mem 61=0 ∧ v.input=s.input ∧ v.output=s.output ∧ (∀j,untouched g h q j → v.mem j=s.mem j) ∧
      (∀i,i=0 ∨ i=1 ∨ i=11 ∨ i=12 → v.mem (g+i)=s.mem (g+i)) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*((search back strict).degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc ((search back strict).emit.code pc) →
        Matches s (RAM.view st) → ∃ j,j ≤ ((search back strict).emit.size+2)*n ∧ (DynBrooks.run P ω st j).pc=pc+(search back strict).emit.size ∧
          Matches v (RAM.view (DynBrooks.run P ω st j)) ∧ (∀i<j,¬IsCompleted P (DynBrooks.run P ω st i)) ∧
          ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
