-- Prove2me | Theorems.hex_9c.hex_2f.Thm_DynApproxIdx_Main_native_measured_splice_repair_schedule
-- name    : DynApproxIdx.Main.native_measured_splice_repair_schedule
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:15:27.629084+00:00
-- url     : https://prove2.me/theorems/9c2f0242-1250-5145-9b03-6af75f53d4b8
-- title:
--   Native execution of the bounded measured splice repair sweep
-- statement:
--   The actual linked program realizes the full repair schedule on concrete source and companion addresses, preserves every unrelated value, and uses at most (2h+1)(11W+4)+6 bounded commands for height h and W fresh words. For an actual placed splice tree the returned buffer contains at most W distinct reachable source pointers and is a legal construction sequence through the root.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fa.hex_73.Def_DynApproxIdx_Main_NativeCompanionSchedule

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredCompanionSweep DynApproxIdx.Main.MeasuredSpliceCompanion DynApproxIdx.Main.NativeCompanionSchedule DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_measured_splice_repair_schedule (g : Layout) (old : Finset ℕ) :
    NativeCompanionSchedule.program.room ∧
    (∀ s,Valid g → Image g s ∅ ⟨old,[]⟩ →
      ∃ k d,BEval g.R NativeCompanionSchedule.program s k d ∧ k ≤ (2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+6 ∧
        Image g d (demands g.original.mem g.lo g.hi g.root g.depthLimit) (repair g.original.mem g.lo g.hi g.root g.depthLimit old)) ∧
    (∀ (s : NatState),Valid g → Image g s ∅ ⟨old,[]⟩ →
      ∀ (σ w : ℕ),g.R=cap σ → 8*(NativeCompanionSchedule.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc (NativeCompanionSchedule.program.emit.code pc) → Matches s (view c) →
        let calls:=(repair g.original.mem g.lo g.hi g.root g.depthLimit old).callsRev.reverse
        ∃ steps,steps ≤ (NativeCompanionSchedule.program.emit.size+2)*((2*g.depthLimit+1)*(11*(g.hi-g.lo)+4)+6) ∧ let out:=run P ω c steps
          out.pc=pc+NativeCompanionSchedule.program.emit.size ∧ (out.mem 39).toNat=g.jobs+calls.length ∧
          (∀ j (idx : j<calls.length),(out.mem (g.jobs+j)).toNat=calls[j]) ∧ out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → ¬allowed g j → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ B (t : SignatureArena.Bin),SignatureArena.placed B g.R g.hi g.original.mem g.root t →
      (∀ q∈nodes g.original.mem g.root t,128 ≤ q ∧ q+13 ≤ g.hi ∧ (g.original.mem q=0 ∨ g.original.mem q=1 ∧
        g.original.mem (q+5)∈nodes g.original.mem g.root t ∧ g.original.mem (q+6)∈nodes g.original.mem g.root t)) ∧
      (g.lo ≤ g.hi → previous g.original.mem g.lo old g.root t → depth t ≤ g.depthLimit →
        let a:=demands g.original.mem g.lo g.hi g.root g.depthLimit
        let d:=repair g.original.mem g.lo g.hi g.root g.depthLimit old
        g.root∈d.done ∧ a ⊆ nodes g.original.mem g.root t ∧ Legal g.original.mem g.lo g.hi a old d.callsRev.reverse d.done ∧
        d.callsRev.Nodup ∧ d.callsRev.length ≤ g.hi-g.lo ∧ d.done=old∪d.callsRev.toFinset) := by sorry

end DynApproxIdx.Main
