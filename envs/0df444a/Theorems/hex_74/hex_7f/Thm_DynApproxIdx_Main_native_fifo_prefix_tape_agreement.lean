-- Prove2me | Theorems.hex_74.hex_7f.Thm_DynApproxIdx_Main_native_fifo_prefix_tape_agreement
-- name    : DynApproxIdx.Main.native_fifo_prefix_tape_agreement
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:15:51.951806+00:00
-- url     : https://prove2.me/theorems/747f64ad-1c5a-501e-bec0-2cc6c6a45327
-- title:
--   Matching native coin tapes remain matched at every earlier operation
-- statement:
--   Every request made by a native execution stopped at an earlier external-operation boundary uses the same chronological index and virtual lane address in an execution allowed to continue farther. Thus a pair of tapes matched for the longer horizon is matched for every earlier horizon.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Bootstrap accounting in the phased transformation.

import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_prefix_tape_agreement (R:Program) (cap slice k:ℕ) (σ:List Op) (short long w:ℕ) (le:short≤long) :
    (∀ (ω:ℕ→BitVec w) (n a:ℕ),demandAt (demand R cap slice k σ short w) ω n=some a →
      demandAt (demand R cap slice k σ long w) ω n=some a) ∧
    ∀ ω v,DemandMatches (demand R cap slice k σ long w) ω v → DemandMatches (demand R cap slice k σ short w) ω v := by sorry
end DynApproxIdx.Main
