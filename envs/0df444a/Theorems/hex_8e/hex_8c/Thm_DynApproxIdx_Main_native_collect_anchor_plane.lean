-- Prove2me | Theorems.hex_8e.hex_8c.Thm_DynApproxIdx_Main_native_collect_anchor_plane
-- name    : DynApproxIdx.Main.native_collect_anchor_plane
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:25:36.525636+00:00
-- url     : https://prove2.me/theorems/8e8c1a4a-8fb5-5d58-98e7-2ddb13abbe77
-- title:
--   Collect every matching live anchor row in a reusable caller buffer
-- statement:
--   An in-memory rectangle query records every live matching point row exactly once. Native instructions take time proportional to the squared tree height plus the number of results. External input, output, all table entries outside the buffer, and the original identifiers are preserved. The cursor starts at zero.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the report-all subroutine and stable text-anchor lookup.

import Definitions.hex_a0.hex_47.Def_DynApproxIdx_Main_AnchorReportBuffer

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.RangeTableArenas DynApproxIdx.Main.BuildingRangeTables DynApproxIdx.Main.AnchorPlaneRows DynApproxIdx.Main.RectangleWitness DynApproxIdx.Main.AnchorPlaneOperations DynApproxIdx.Main.AnchorReportBuffer

theorem native_collect_anchor_plane :
    ∃ B:ℕ,∀ (pts:Points) (active:Set ℕ) (a b c d base bank buf σ:ℕ) (s:NatState),
      active ⊆ {j | j<pts.length} → AnchorPlaneOperations.Ready base bank s pts active →
      BoundedWords (pointWords pts) σ → BoundedWords (RROp.report a b c d).words σ →
      base<cap σ → bank<cap σ → buf<cap σ → bank≠buf → bank+1≠buf →
      s.mem 59=base → s.mem 58=bank → s.mem 60=buf → s.mem 51=a → s.mem 52=b → s.mem 53=c → s.mem 54=d →
      ∃ (out:List ℕ) (n:ℕ) (v:NatState),BEval (cap σ) AnchorReportBuffer.query s n v ∧
        n  ≤  B*((H pts.length)^2+out.length) ∧ out.Nodup ∧ (∀i,i∈out ↔ i∈inRect pts active a b c d) ∧
        Saved base buf v out ∧ v.mem 62=0 ∧ v.mem 59=base ∧ v.mem 58=bank ∧ v.mem 60=buf ∧
        AnchorPlaneOperations.Ready base bank v pts active ∧ v.input=s.input ∧ v.output=s.output ∧
        (∀i,Unwritten base buf out.length i → v.mem i=s.mem i) ∧
        ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
          (8*(AnchorReportBuffer.query.degree+1))*Nat.clog 2 (σ+3)  ≤  w → st.pc=pc →
          At P pc (AnchorReportBuffer.query.emit.code pc) → Matches s (view st) →
          ∃ j,j  ≤  (AnchorReportBuffer.query.emit.size+2)*n ∧ (run P ω st j).pc=pc+AnchorReportBuffer.query.emit.size ∧
            Matches v (view (run P ω st j)) ∧ (∀i<j,¬IsCompleted P (run P ω st i)) ∧
            ∀i  ≤  j,(run P ω st i).coinPos=st.coinPos ∧ usedCells (run P ω st i)  ≤  usedCells st+i := by sorry
end DynApproxIdx.Main
