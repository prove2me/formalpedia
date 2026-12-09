-- Prove2me | Theorems.hex_c2.hex_34.Thm_DynApproxIdx_Main_native_disjoint_range_table_execution
-- name    : DynApproxIdx.Main.native_disjoint_range_table_execution
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:14:41.815817+00:00
-- url     : https://prove2.me/theorems/c2345e96-f203-5d28-a1d8-e666d89f55ba
-- title:
--   Execute independent decremental rectangle tables in one physical word RAM
-- statement:
--   A checked command trace on one local range tree runs at a relocatable program offset on the shared heap. Distinct table numbers have disjoint physical cells. The resulting bounded trace retains exactly the same number of source commands and effects on the selected table, together with a native tick bound, preservation of every other table, and the coin and memory estimates at intermediate ticks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the multiple point sets of a two-sided dictionary and independent dyadic blocks.

import Definitions.hex_a0.hex_0a.Def_DynApproxIdx_Main_RangeTableArenas

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas

theorem native_disjoint_range_table_execution (cmd:Cmd) (base bank σ w pc n:ℕ) (s u t:NatState) (P:Program)
    (ω:ℕ→BitVec w) (st:Config w) (permit:permits cmd=true) (room:(embedCmd cmd).room)
    (baseFit:base<cap σ) (bankFit:bank<cap σ)
    (wide:(8*((embedCmd cmd).degree+1))*Nat.clog 2 (σ+3) ≤ w)
    (trace:BEval (cap σ) cmd s n u) (img:Image base bank s t)
    (entry:st.pc=pc) (code:At P pc ((embedCmd cmd).emit.code pc)) (start:Matches t (view st)) :
    ∃ (ticks:ℕ) (v:NatState),BEval (cap σ) (embedCmd cmd) t n v ∧ Image base bank u v ∧
      (∀i,Untouched base bank i → v.mem i=t.mem i) ∧
      ticks ≤ ((embedCmd cmd).emit.size+2)*n ∧ (run P ω st ticks).pc=pc+(embedCmd cmd).emit.size ∧
      Matches v (view (run P ω st ticks)) ∧
      (∀ other,other≠bank → ∀a,(run P ω st ticks).mem (cell base other a)=st.mem (cell base other a)) ∧
      (∀j<ticks,¬IsCompleted P (run P ω st j)) ∧
      ∀j≤ticks,(run P ω st j).coinPos=st.coinPos ∧ usedCells (run P ω st j) ≤ usedCells st+j := by sorry
end DynApproxIdx.Main
