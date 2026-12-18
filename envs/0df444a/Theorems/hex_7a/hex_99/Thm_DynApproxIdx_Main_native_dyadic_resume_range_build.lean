-- Prove2me | Theorems.hex_7a.hex_99.Thm_DynApproxIdx_Main_native_dyadic_resume_range_build
-- name    : DynApproxIdx.Main.native_dyadic_resume_range_build
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:35:04.523734+00:00
-- url     : https://prove2.me/theorems/7a99061e-d7fc-5b86-ae16-2a0f50040b17
-- title:
--   Resume one physical range-tree build slice in a stable dyadic slot
-- statement:
--   Implement a single native fragment, fixed before the machine word size, that advances the concrete range-tree constructor on an insertion tick of a positive-level block's build phase. The immutable point words and a checkpoint of the actual standalone builder run are stored in the block's stable slot. Under the word and address bounds, use the stored input and execute one native slice with time linear in the given quota. Preserve other slots and host streams, and store the exact builder checkpoint for the next insertion clock. Maintain the packed allocation log with at most one added entry per virtual step. Header word 7 stores the updated allocation count. All other header words at indices 4 and above are preserved.
-- source:
--   Charalampopoulos, Ellert, and Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, Sections 7.1–7.2 and Fact 8.3. These are proposed native refinements of the delayed dyadic schedule and deletion-only geometric backend. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_2a.hex_87.Def_DynApproxIdx_Main_NativeDyadicScheduler

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDyadicScheduler
open DynApproxIdx.Main.DelayedDyadicCover (Block building replaying phaseSlots startRank phaseStart residentOrdinals cover)
open DynApproxIdx.Main.ErrataRebuild (Action Invariant target)
open DynApproxIdx.Main.PairedStaticRectangles (Point livePoints pointIDs pointOpLog)

theorem DynApproxIdx.Main.native_dyadic_resume_range_build :
    ∃ (frag : RangeTree.RAM.Block) (C : ℕ), 0 < C ∧
      ∀ {w pc n quota virtualLimit addressBound : ℕ}
        (b : Block) (pts : List Point) (locations : List (ℕ × ℕ))
        (P : Program) (ω : ℕ → BitVec w) (s : Config w),
      w ≥ 8 → b.1 ≠ 0 → building b n →
      RangeTree.RAM.buildProgram.length + 1 < 2^w →
      s.pc = pc → RangeTree.RAM.At P pc (frag.code pc) → args s [slot b, quota] →
      inputFits w (pointWords pts) →
      (pointWords pts).length < addressBound →
      addressFits w (slot b) addressBound →
      8 < addressBound →
      (∀ j < virtualLimit, j < addressBound ∧ Nat.pair 1 j < addressBound) →
      2 * (locations.length + quota) + 1 < addressBound →
      BuildFits (w := w) virtualLimit pts (quota * (phaseSlots n b 1 + 1)) →
      payloadLog s b locations →
      checkpoint s b (pointWords pts) (wholeBuild pts (quota * phaseSlots n b 1)) →
      FragmentRun P ω s (pc + frag.size) (slot b) (C * (quota + 1)) fun z =>
        checkpoint z b (pointWords pts) (wholeBuild pts (quota * phaseSlots (n+1) b 1)) ∧
        (∃ locations', payloadLog z b locations' ∧ locations'.take locations.length = locations ∧
          locations'.length ≤ locations.length + quota) ∧
        (∀ i ≥ 4, i ≠ 7 → z.mem (addr (slot b) 0 i) = s.mem (addr (slot b) 0 i)) ∧
        ∀ f i, 3 ≤ f → f ≤ 5 → z.mem (addr (slot b) f i) = s.mem (addr (slot b) f i) := by sorry
