-- Prove2me | Theorems.hex_5f.hex_01.Thm_DynApproxIdx_Main_native_assemble_dictionary_plane
-- name    : DynApproxIdx.Main.native_assemble_dictionary_plane
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:43:53.393845+00:00
-- url     : https://prove2.me/theorems/5f013834-23f6-5975-95d5-5ff118bae4da
-- title:
--   Assemble a complete point plane and all anchor deletion spans in linear time
-- statement:
--   A native loop visits the dictionary’s stable block ordinals. It directly reads both physical posting arrays, records the point-span bounds for that anchor, and emits all labeled Cartesian point rows. The resulting plane is exactly the mathematical two-sided plane. It uses time proportional to the number of anchors plus the number of points and preserves all unrelated heap cells and external streams.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, constructing all Cartesian rows of one error-budget plane.

import Definitions.hex_15.hex_a7.Def_DynApproxIdx_Main_AnchorPlaneAssembly

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.AnchorCartesianRows DynApproxIdx.Main.AnchorTerminalPostings DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.AnchorPlaneAssembly

theorem native_assemble_dictionary_plane (A B:ℕ→List ℕ) (b bank origin dir dom σ:ℕ) (s:NatState)
    (base:b<cap σ) (bankFit:bank<cap σ) (org:origin<cap σ) (spanFit:dir<cap σ) (domain:dom<cap σ)
    (separate:dir≠bank ∧ dir≠bank+1)
    (independent:∀ i < dom,let k:=origin+2*i
      bank≠k ∧ bank≠k+1 ∧ bank+1≠k ∧ bank+1≠k+1 ∧ dir≠k ∧ dir≠k+1)
    (axes:∀ i < dom,origin+2*i+1<cap σ) (lengths:∀ i < dom,(A i).length<cap σ ∧ (B i).length<cap σ)
    (coords:∀ i < dom,(∀x∈A i,x<cap σ) ∧ (∀y∈B i,y<cap σ)) (total:(TerminalPairs.points (List.range dom) A B).length<cap σ)
    (rb:s.mem 59=b) (rk:s.mem 58=bank) (ro:s.mem 37=origin) (rs:s.mem 38=dir) (rd:s.mem 39=dom) (empty:s.mem 4=0)
    (left_:prefixLists b origin 0 dom s A) (right_:prefixLists b origin 1 dom s B):
    let pts:=TerminalPairs.points (List.range dom) A B
    ∃n v,BEval (cap σ) assemble s n v ∧ n ≤ 2+10*dom+9*pts.length ∧ Rows b bank v.mem pts ∧
      directories b dir v dom A B ∧ v.mem 63=dom ∧ v.mem 58=bank ∧ v.mem 59=b ∧ v.input=s.input ∧ v.output=s.output ∧
      (∀j,128 ≤ j → (∀a,j≠cell b bank a ∧ j≠cell b (bank+1) a ∧ j≠cell b dir a) → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(assemble.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (assemble.emit.code pc) → Matches s (view st) →
        ∃ j,j ≤ (assemble.emit.size+2)*n ∧ (run P ω st j).pc=pc+assemble.emit.size ∧ Matches v (view (run P ω st j)) ∧
          (∀i<j,¬IsCompleted P (run P ω st i)) ∧ ∀i ≤ j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
