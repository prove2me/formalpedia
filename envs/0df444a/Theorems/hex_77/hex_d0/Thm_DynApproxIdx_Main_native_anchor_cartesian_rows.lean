-- Prove2me | Theorems.hex_77.hex_d0.Thm_DynApproxIdx_Main_native_anchor_cartesian_rows
-- name    : DynApproxIdx.Main.native_anchor_cartesian_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:30:24.654976+00:00
-- url     : https://prove2.me/theorems/77d01e65-0638-532a-9cee-825153e0398b
-- title:
--   Emit all terminal coordinate pairs for one stable anchor on the native RAM
-- statement:
--   From two stored arrays of ranked terminal coordinates, append exactly the Cartesian product labeled with the original anchor identifier to the prepared columns. The procedure takes constant time per pair, including when either axis is empty. Outside the four designated registers and the newly appended rows, the entire physical heap is unchanged. The returned count also gives a contiguous interval for eventual tombstoning.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, the Cartesian products of the two one-sided terminal sets.

import Definitions.hex_fa.hex_46.Def_DynApproxIdx_Main_AnchorCartesianRows

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.AnchorCartesianRows

theorem native_anchor_cartesian_rows (pts:Points) (xs ys:List ℕ) (id base bank axes σ:ℕ) (s:NatState)
    (data:Rows base bank s.mem pts) (src:Sources base axes s xs ys)
    (rb:s.mem 59=base) (rk:s.mem 58=bank) (ra:s.mem 49=axes) (xx:s.mem 45=xs.length) (yy:s.mem 46=ys.length) (which:s.mem 53=id)
    (separate:bank≠axes ∧ bank≠axes+1 ∧ bank+1≠axes ∧ bank+1≠axes+1)
    (bb:base<cap σ) (bk:bank<cap σ) (ba:axes<cap σ) (bi:id<cap σ)
    (bx:xs.length<cap σ) (by_:ys.length<cap σ) (ax:∀x∈xs,x<cap σ) (ay:∀y∈ys,y<cap σ)
    (total:xs.length*ys.length<cap σ) (space:pts.length+xs.length*ys.length ≤ cap σ) :
    ∃v,BEval (cap σ) AnchorCartesianRows.append s (9*(xs.length*ys.length)+2) v ∧
      Rows base bank v.mem (pts++TerminalPairs.points [id] (fun _=>xs) (fun _=>ys)) ∧ v.mem 47=xs.length*ys.length ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀j,j≠4 → j≠47 → j≠51 → j≠52 →
        ¬Writes base bank pts.length (xs.length*ys.length) j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(AnchorCartesianRows.append.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (AnchorCartesianRows.append.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (AnchorCartesianRows.append.emit.size+2)*(9*(xs.length*ys.length)+2) ∧
          (run P ω st j).pc=pc+AnchorCartesianRows.append.emit.size ∧ Matches v (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
