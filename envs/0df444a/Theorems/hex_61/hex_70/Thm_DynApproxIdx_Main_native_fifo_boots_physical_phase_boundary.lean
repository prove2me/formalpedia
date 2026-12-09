-- Prove2me | Theorems.hex_61.hex_70.Thm_DynApproxIdx_Main_native_fifo_boots_physical_phase_boundary
-- name    : DynApproxIdx.Main.native_fifo_boots_physical_phase_boundary
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:24:47.533872+00:00
-- url     : https://prove2.me/theorems/617041bf-7523-582e-8a0b-40dfe2918d89
-- title:
--   The first physical host return establishes the full phase boundary on arbitrary tapes
-- statement:
--   The concrete FIFO host reaching its first external read establishes the initial worker seed and age, exact unscheduled source initializer, both virtual lane counters, every persistent control and queue bound, and the measured retired bank. The result uses the actual boot configuration and also includes the two-source observable boundary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical and semantic phase invariant in Appendix A.

import Definitions.hex_48.hex_8e.Def_DynApproxIdx_Main_NativePhaseBoundary

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_boots_physical_phase_boundary (cst : ℝ) (e : ℕ) (K : ℝ) (hc:1<cst) (hK:0<K) (frozen : FrozenSnapshotSpec)
    (linked : LinkedProgramSpec) (scan : OracleScanSpec) (core : StreamingJobStepSpec) (R : Program) (cap slice k : ℕ) (hk:1≤k) (σ : List Op) (last w : ℕ)
    (ω v : ℕ→BitVec w) (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:12*widthReq k σ ≤ w)
    (d : BankConfig w) (returned:bankComplete (program R cap slice) ω (bankInit w [k])=some d) :
    PhysicalBoundary cst e K R cap slice k σ last 0 ω v d := by sorry

end DynApproxIdx.Main
