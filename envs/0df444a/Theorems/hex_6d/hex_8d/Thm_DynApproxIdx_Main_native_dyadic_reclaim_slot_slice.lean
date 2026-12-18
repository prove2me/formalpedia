-- Prove2me | Theorems.hex_6d.hex_8d.Thm_DynApproxIdx_Main_native_dyadic_reclaim_slot_slice
-- name    : DynApproxIdx.Main.native_dyadic_reclaim_slot_slice
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:56:17.822341+00:00
-- url     : https://prove2.me/theorems/6d8dbc74-cb7b-5f7a-b7ac-5c8a77e04526
-- title:
--   Reclaim a bounded slice of a retired dyadic block's physical slot
-- statement:
--   Implement a fixed native fragment that reclaims a positive-level block retired by the dyadic frontier. Assume the slot has a packed, duplicate-free allocation descriptor and a cursor. Clear up to the supplied quota of recorded payload locations and their allocation metadata, retaining the exact cursor on partial completion. When the cursor reaches the end, all words of the slot's owned fields are zero. Charge time proportional to one plus the number of locations processed, even when the requested quota exceeds the remainder.
-- source:
--   Charalampopoulos, Ellert, and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, Sections 7.1–7.2 and Fact 8.3. These are proposed native refinements of the delayed dyadic schedule and deletion-only geometric backend. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem DynApproxIdx.Main.native_dyadic_reclaim_slot_slice :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n done quota addressBound : ℕ}
        (b : Block) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → b.2 < startRank n b.1 →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      addressFits w (slot b) addressBound →
      2*locations.length+8 < addressBound →
      (∀ f i, (f,i) ∈ locations → i < addressBound ∧ Nat.pair f i < addressBound) →
      sweepHeader s b → sweepState s b done locations →
      let stop := min (done+quota) locations.length
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (1 + (stop - done))) fun z =>
        if stop = locations.length then free z b
        else sweepHeader z b ∧ sweepState z b stop locations := by sorry
