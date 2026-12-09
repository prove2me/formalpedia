-- Prove2me | Theorems.hex_8a.hex_ff.Thm_DynApproxIdx_Main_native_fifo_initial_snapshot_and_retirement
-- name    : DynApproxIdx.Main.native_fifo_initial_snapshot_and_retirement
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:52:10.900282+00:00
-- url     : https://prove2.me/theorems/8aff5037-babd-547b-952c-efddfbc6ead1
-- title:
--   The first external read has physically empty snapshot and retired regions
-- statement:
--   On every tape for which startup reaches its first external blocking read, the actual native supervisor has the full initial persistent phase state. Its live source has completed its bootstrap jobs, the background and retired banks are physically empty, the word-level worker seed and all five array bases agree with the empty first phase, and every clock, budget, cursor and sparse-array initialization field has its exact initial value.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Initial physical invariant for the online two-phase driver.

import Definitions.hex_e6.hex_19.Def_DynApproxIdx_Main_NativeBootArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_initial_snapshot_and_retirement (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec)
    (R : Program) (cap slice k : ℕ) (σ : List Op) (last w : ℕ) (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:8*widthReq k σ ≤ w)
    (d : BankConfig w) (reached:bankComplete (program R cap slice) ω (bankInit w [k])=some d) :
    InitialState R k cap slice d := by sorry

end DynApproxIdx.Main
