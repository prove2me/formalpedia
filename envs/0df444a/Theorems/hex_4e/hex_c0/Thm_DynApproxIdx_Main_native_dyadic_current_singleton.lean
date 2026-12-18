-- Prove2me | Theorems.hex_4e.hex_c0.Thm_DynApproxIdx_Main_native_dyadic_current_singleton
-- name    : DynApproxIdx.Main.native_dyadic_current_singleton
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:57:29.837597+00:00
-- url     : https://prove2.me/theorems/4ec02ec5-b43f-57b1-adb3-7db8b5f05ce8
-- title:
--   Install, delete from, and release a physical current singleton
-- statement:
--   Implement fixed constant-time fragments for the current level-zero record. Install its fresh identifier and live bit in a free slot at the current insertion ordinal. Mark a selected singleton dead by changing just its liveness cell. When its ordinal is retired and the slot contains only the singleton fields, release its owner and payload. Each fragment preserves other slots and the host input, output, and coin cursor.
-- source:
--   Charalampopoulos, Ellert, and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, Sections 7.1–7.2 and Fact 8.3. These are proposed native refinements of the delayed dyadic schedule and deletion-only geometric backend. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem DynApproxIdx.Main.native_dyadic_current_singleton :
    ∃ (install markDead release : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc addressBound : ℕ} (n ord id : ℕ) (P : Program)
        (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → addressFits w (slot (0,ord)) addressBound → 9 < addressBound →
      ord + 1 < 2^w → id < 2^w → s.pc = pc →
      (ord = n → free s (0,ord) → args s [slot (0,ord), ord, id] →
        RangeTree.RAM.At P pc (install.code pc) →
        FragmentRun P ω s (pc + install.size) (slot (0,ord)) C fun z =>
          singleton z ord id true ∧
          ∀ f i, (f,i) ∉ ([(0,0),(0,8),(0,9)] : List (ℕ × ℕ)) →
            z.mem (addr (slot (0,ord)) f i) = s.mem (addr (slot (0,ord)) f i)) ∧
      ((0,ord) ∈ cover n → singleton s ord id true → args s [slot (0,ord)] →
        RangeTree.RAM.At P pc (markDead.code pc) →
        FragmentRun P ω s (pc + markDead.size) (slot (0,ord)) C fun z =>
          singleton z ord id false ∧
          ∀ f i, (f,i) ≠ (0,9) →
            z.mem (addr (slot (0,ord)) f i) = s.mem (addr (slot (0,ord)) f i)) ∧
      (ord < startRank n 0 → (singleton s ord id true ∨ singleton s ord id false) →
        (∀ f ≤ 7, ∀ i, (f,i) ∉ ([(0,0),(0,8),(0,9)] : List (ℕ × ℕ)) →
          s.mem (addr (slot (0,ord)) f i) = 0) →
        args s [slot (0,ord)] → RangeTree.RAM.At P pc (release.code pc) →
        FragmentRun P ω s (pc + release.size) (slot (0,ord)) C fun z => free z (0,ord)) := by sorry
