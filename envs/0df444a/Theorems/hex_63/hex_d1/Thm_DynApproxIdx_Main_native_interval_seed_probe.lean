-- Prove2me | Theorems.hex_63.hex_d1.Thm_DynApproxIdx_Main_native_interval_seed_probe
-- name    : DynApproxIdx.Main.native_interval_seed_probe
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T10:34:06.149477+00:00
-- url     : https://prove2.me/theorems/63d1c455-80a3-56a3-bd9e-1b2b676a1f99
-- title:
--   Search the stored global seed array for an occurrence in a reporting interval
-- statement:
--   Given a physical array of seed positions and two inclusive endpoints, the word RAM computes the exact seed-probe Boolean and preserves the array. It uses at most seven plus eight times the number of midpoint probes in abstract commands, with a logarithmic bound on the number of probes, including empty arrays and unsuccessful searches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, binary searches for the two endpoints of a terminal prefix range.

import Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main.RangeTree DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeSeedProbe

theorem native_interval_seed_probe (σ base lo hi:ℕ) (keys:Array ℕ) (s:NatState) (lb:128 ≤ base) (end_:base+keys.size<cap σ)
    (lf:lo<cap σ) (hf:hi<cap σ) (fits:∀i (h:i<keys.size),keys[i]<cap σ) (ok:Ready base lo hi keys s):
    let ans:=ReportingIntervals.seedProbe keys lo hi
    ∃n v,BEval (cap σ) NativeSeedProbe.program s n v ∧ n ≤ 7+8*ans.2.length ∧ ans.2.length≤Nat.clog 2 (keys.size+1) ∧
      v.mem 22=(if ans.1 then 1 else 0) ∧ v.input=s.input ∧ v.output=s.output ∧ (∀j,¬scratch j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(NativeSeedProbe.program.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (NativeSeedProbe.program.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (NativeSeedProbe.program.emit.size+2)*n ∧ (DynBrooks.run P ω st j).pc=pc+NativeSeedProbe.program.emit.size ∧
          Matches v (view (DynBrooks.run P ω st j)) ∧ (∀i<j,¬IsCompleted P (DynBrooks.run P ω st i)) ∧
          ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i := by sorry
end DynApproxIdx.Main
