-- Prove2me | Theorems.hex_b1.hex_a2.Thm_DynApproxIdx_Main_native_measured_anchor_lookup
-- name    : DynApproxIdx.Main.native_measured_anchor_lookup
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:44:45.437004+00:00
-- url     : https://prove2.me/theorems/b1a21375-de91-5003-9cf7-6ee49b38b23e
-- title:
--   Physical lookup of run rows and stable anchor positions in logarithmic native time
-- statement:
--   This actual executable leaves its three result registers pointing at the selected leaf and measuring its prefix and remaining offset. It handles raw coordinates and duplicate inactive positions, and agrees exactly with the bounded queries on numeric run-row and frozen gap indexes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_a7.hex_19.Def_DynApproxIdx_Main_MeasuredAnchorRAMLookup

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_measured_anchor_lookup (axis tally : Axis) :
    (∀ (t : Tree) (σ w : ℕ) (s : NatState) (p q : ℕ), stored (cap σ) s.mem p t → s.mem 50=p → s.mem 51=q → q<cap σ →
      (8*((program axis tally).degree+1))*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((program axis tally).emit.code pc) → Matches s (view c) →
        let target:=choose axis tally 0 q t
        ∃ steps,steps ≤ ((program axis tally).emit.size+2)*(5*height t+2) ∧
          let out:=run P ω c steps
          out.pc=pc+(program axis tally).emit.size ∧ (out.mem 51).toNat=target.residual ∧
          (out.mem 52).toNat=target.skipped ∧ stored (cap σ) (fun j=>(out.mem j).toNat) (out.mem 50).toNat (.leaf target.item) ∧
          out.input=c.input ∧ out.output=c.output ∧ (∀ j,Outside 64 j → j≠50 → j≠51 → j≠52 → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    (∀ (t : Tree) (q : ℕ),q<weight axis t →
      let r:=choose axis tally 0 q t
      ∃ front back,contents t=front++r.item::back ∧ r.skipped=total tally front ∧ q=total axis front+r.residual ∧ r.residual<weight axis (.leaf r.item)) ∧
    (∀ (h : ℕ) (t : IndexedAnchorRows.RowTree),MeasuredSequence.Good IndexedAnchorRows.operations h t →
      height (encode rowPayload t) ≤ 2*h ∧ ∀ off q,let r:=choose .rows .letters off q (encode rowPayload t)
        (r.skipped,r.item.first,r.item.second)=(IndexedAnchorRows.lookup off q t).1) ∧
    ∀ (h : ℕ) (t : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations h t →
      height (encode gapPayload t) ≤ 2*h ∧ ∀ off q,let r:=choose .rows .letters off q (encode gapPayload t)
        (r.skipped+r.item.letters,decide (r.item.live=1))=(FrozenAnchorCoordinates.readTree off q t).1 := by sorry

end DynApproxIdx.Main
