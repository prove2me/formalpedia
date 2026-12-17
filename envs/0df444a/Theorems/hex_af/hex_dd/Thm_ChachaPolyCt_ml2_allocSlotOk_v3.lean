-- Prove2me | Theorems.hex_af.hex_dd.Thm_ChachaPolyCt_ml2_allocSlotOk_v3
-- name    : ChachaPolyCt.ml2_allocSlotOk_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:14:29.906986+00:00
-- url     : https://prove2.me/theorems/afddfa81-006b-52f7-9ff2-fd0a292c52c0
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — alloc_slot as a constant-time internal call (third edition)
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statement `ChachaPolyCt.minv_mallocImplZOk_nested_v4` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2`, `AvailNotLazy` of bundle `Def_ChachaPolyCt_MInv_v4` and `StateInvTrim` of bundle `Def_ChachaPolyCt_StateInvTrim`.
--
--   `alloc_slot(sc, req)` (`0x100be24`, called from `__libc_malloc_impl` at `0x100ca58` and from itself at `0x100c50c`, with `try_avail`, `alloc_group`, `activate_group`, `dequeue`, `queue`, `size_to_class` and the nested group's `enframe` inlined): claims a slot (`w.idx`, returned in `x0`) of the group at `w.gPos` of the new pure state `w.st`, a group of class `sc` at the head of its active ring, with room for `req` bytes. The memory represents `w.st` with the slot's `avail_mask` bit cleared (`claimSlot`); the slot's header is not yet written. The chain of nested groups takes at most `slotDepth sc` `meta` slots, one `meta_area` page (physical memory and, for a new reservation, address space) when fewer are ready, and one group mapping. The entry state's pure state meets `Mng.StateInv`; the returned `w.st` meets `StateInvTrim`.
--
--   Third edition of `ChachaPolyCt.ml2_allocSlotOk`: the same statement as the second edition, `ChachaPolyCt.ml2_allocSlotOk_v2`, except that the postcondition asks `StateInvTrim w.st` where the second edition asked `Mng.StateInv w.st`. The second edition is false: when `alloc_group` maps a group of one slot trimmed below its class's stride (for example class 34, 13,088-byte stride, with a 12,000-byte request and no earlier use of the class: a 3-page mapping, stride 12,272), `alloc_slot` returns that group with its slot's `avail_mask` bit set, which `Mng.StateInv`'s class-stride clause forbids. `StateInvTrim` exempts trimmed groups from that one clause. Once the caller hands the slot out, the group has no mask bit, and `Mng.StateInv` holds again.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's alloc_slot as a constant-time internal call, third edition (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim

open ChachaPolyCt

theorem ChachaPolyCt.ml2_allocSlotOk_v3 :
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
          StateInvTrim w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L (claimSlot w.st w.gPos w.idx) w.rs p.fl s ∧
          MGrow p.st w.st p.rs w.rs p.fl s₀ s ∧
          ClaimOk p.sc p.req w.st w.gPos w.idx s) := by
  sorry
