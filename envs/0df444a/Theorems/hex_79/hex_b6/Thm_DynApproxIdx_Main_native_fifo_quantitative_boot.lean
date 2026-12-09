-- Prove2me | Theorems.hex_79.hex_b6.Thm_DynApproxIdx_Main_native_fifo_quantitative_boot
-- name    : DynApproxIdx.Main.native_fifo_quantitative_boot
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:54:25.813492+00:00
-- url     : https://prove2.me/theorems/79b6aab1-37c8-5d24-a2a5-a1d8657b0b18
-- title:
--   Time and peak space of the entire native replay bootstrap
-- statement:
--   The actual native initialization processes the two-word source header, the full sequence of padded inserts and deletions at scale 2^k, and the first phase launch. If the source initializer takes at most I instructions, each source edit takes at most E, and the source uses at most Z cells, the first external read occurs after at most the bootstrap block length plus (|R|+50)(I+1+2·2^k(E+1))+416+|R|+5k ticks. Every preceding physical state uses at most Z+31 sparse words, irrespective of how many bootstrap edits have finished.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sequential seeding of the live instance and first background phase.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_quantitative_boot (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last : ℕ) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:8*widthReq k σ ≤ w)
    (I E Z : ℕ) (times : SourceJobTimes R (laneWords 0 v) k (2^k) (snapshotScript k []) I E)
    (mems : SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) Z) :
    let L:=program R cap slice;let root:=bankInit w [k];let loc:=address R cap slice
    ∃ t,BankCompleted L (bankRun L ω root t) ∧ (∀j<t,¬BankCompleted L (bankRun L ω root j)) ∧
      t≤(block R cap slice loc .start).length+(R.length+50)*((I+1)+2*(2^k)*(E+1))+416+R.length+5*k ∧
      ∀j≤t,(bankRun L ω root j).cells.support.card≤Z+31 := by sorry
end DynApproxIdx.Main
