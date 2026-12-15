-- Prove2me | Theorems.hex_b2.hex_0e.Thm_ChachaPolyCt_ml2_allocSlotOk_v2
-- name    : ChachaPolyCt.ml2_allocSlotOk_v2
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-15T02:28:09.275414+00:00
-- url     : https://prove2.me/theorems/b20ec0c2-378d-5fc3-89bd-da915ffaa4a9
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — alloc_slot as a constant-time internal call (second edition)
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v4` and `ChachaPolyCt.minv_libcFreeOk_nested_v4` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2` and `AvailNotLazy` of bundle `Def_ChachaPolyCt_MInv_v4`.
--
--   `alloc_slot(sc, req)` (`0x100be24`, called from `__libc_malloc_impl` at `0x100ca58` and from itself at `0x100c50c`, with `try_avail`, `alloc_group`, `activate_group`, `dequeue`, `queue`, `size_to_class` and the nested group's `enframe` inlined): claims a slot (`w.idx`, returned in `x0`) of the group at `w.gPos` of the new pure state `w.st`, a group of class `sc` at the head of its active ring, with room for `req` bytes. The memory represents `w.st` with the slot's `avail_mask` bit cleared (`claimSlot`); the slot's header is not yet written. The chain of nested groups takes at most `slotDepth sc` `meta` slots, one `meta_area` page (physical memory and, for a new reservation, address space) when fewer are ready, and one group mapping.
--
--   Second edition of `ChachaPolyCt.ml2_allocSlotOk`: the precondition and the postcondition also say `AvailNotLazy` (no byte of the `meta_area` pages not yet carved is marked lazily freed), for the entry and the returned pure state. Without it the contract can fail: `alloc_slot` may call `__malloc_alloc_meta`, which may carve a `meta_area` page marked lazily freed; such a page is not writable after `mprotect`, so the `meta_area` header write faults.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's alloc_slot as a constant-time internal call, second edition (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.ml2_allocSlotOk_v2 :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ca5c#64, 0x100c510#64] InMain
        (Arm64Ct.kernelProgram k) 0x100be24#64
        (fun (p : MArgs) s =>
          Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MExtraInv p.st ∧ NoEmptyTrimmed p.st ∧
          MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧ StackOk p.stackLo (allocSlotStack p.sc) s ∧
          s.regs.read 0 = BitVec.ofNat 64 p.sc ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧
          p.sc < 48 ∧ 1 ≤ p.req ∧ p.req + 4 ≤ Mng.sizeClassStride p.sc ∧
          (if metaShort p.st (slotDepth p.sc) then 8192 else 0) + 1081344 ≤ s.physMemAvail ∧
          1081344 ≤ p.B ∧
          (metaShort p.st (slotDepth p.sc) = true → nextReserveBytes p.st ≤ p.B) ∧
          VaRoom s.mem ((if metaShort p.st (slotDepth p.sc) then 1 else 0) + 1) p.B)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          s.regs.read 0 = BitVec.ofNat 64 w.idx ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L (claimSlot w.st w.gPos w.idx) w.rs p.fl s ∧
          MGrow p.st w.st p.rs w.rs p.fl s₀ s ∧
          ClaimOk p.sc p.req w.st w.gPos w.idx s) := by
  sorry
