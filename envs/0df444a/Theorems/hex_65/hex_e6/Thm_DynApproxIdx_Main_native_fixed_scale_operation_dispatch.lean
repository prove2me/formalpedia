-- Prove2me | Theorems.hex_65.hex_e6.Thm_DynApproxIdx_Main_native_fixed_scale_operation_dispatch
-- name    : DynApproxIdx.Main.native_fixed_scale_operation_dispatch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:50:24.870502+00:00
-- url     : https://prove2.me/theorems/65e60e0d-8c58-5efb-9369-52d793c01803
-- title:
--   The initialized controller dispatches updates and completes direct queries
-- statement:
--   The word width supplied by the restricted-sequence contract supports the decoder for every operation. Updates reach the selected handler with their exact input registers, and residual searches receive the unread pattern. Every elementary query completes on every tape, has the recorded correct output, increments the completed operation count and preserves the whole heap outside that counter. Its running time is linear in the pattern and output, with only constant additional space throughout.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_d9.hex_6e.Def_DynApproxIdx_Main_FixedScaleOperationDispatch

namespace DynApproxIdx.Main

open DynBrooks DynApproxIdx.Main.FixedScaleDispatch DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.RangeTree.RAM

theorem native_fixed_scale_operation_dispatch (b power : ℕ) (updates hardQueries : ℕ→Program) :
    let P:=machine b power updates hardQueries;let e:=startPc b power;let update:=endPc e;let hard:=update+(updates update).length
    (∀ (scale k : ℕ) (ops : List DynApproxIdx.Main.Op) (i w : ℕ) (op : DynApproxIdx.Main.Op),1 ≤ k → RestrictedSeq k scale ops →
      ops[i]?=some op → 8*(widthD+1)*Nat.clog 2 (scale+maxLen k ops+maxWord ops+3) ≤ w →
      Domain (8*(scale+maxLen k ops+maxWord ops+3)+132) w k (textAt ops i).length i op) ∧
    (∃ (d C : ℕ),0 < C ∧ ∀ (k scale w : ℕ),2 ≤ scale → k ≤ scale → d*Nat.clog 2 (scale+3) ≤ w →
      ∀ (ω : ℕ→BitVec w) (ops : List (List ℕ)),WithinBounds P ω [k,scale] ops 0 ((C:ℝ)*scale) ((C:ℝ)*scale)) ∧
    (∀ (R w k j : ℕ) (T tail : List ℕ) (op : DynApproxIdx.Main.Op),Domain R w k T.length j op →
      ∀ (ω : ℕ→BitVec w) (c : Config w),c.pc=e → c.input=op.words++tail → Header c k T.length j →
      ∃ ticks,ticks ≤ overhead+4*charge k T.length op ∧ Result e update hard op k j T tail c (run P ω c ticks) ∧
        (∀ l<ticks,¬IsCompleted P (run P ω c l)) ∧
        ∀ l ≤ ticks,(run P ω c l).coinPos=c.coinPos ∧ usedCells (run P ω c l) ≤ usedCells c+overhead) ∧
    (∀ (R w k j idx count cells : ℕ) (T pat inp : List ℕ) (ops : List (List ℕ)) (κ : QKind),Domain R w k T.length j (.qry κ pat) →
      directCount k T.length pat.length κ=some count → ∀ (ω : ℕ→BitVec w) (c : Config w),opStart P ω inp ops idx=some c →
      c.pc=e → c.input=(DynApproxIdx.Main.Op.qry κ pat).words → Header c k T.length j → usedCells c=(cells:ℕ∞) →
      opOutput P ω inp ops idx=some (List.range count).reverse ∧ AnswerOK k pat T (List.range count).reverse κ ∧
      WithinBounds P ω inp ops idx (overhead+4*(pat.length+count):ℕ) (cells+overhead:ℕ) ∧
      ∃ d,complete P ω c=some d ∧ d.pc=e ∧ d.coinPos=c.coinPos ∧ Header d k T.length (j+1) ∧
        ∀i,128 ≤ i → i ≠ header+2 → d.mem i=c.mem i) := by sorry

end DynApproxIdx.Main
