-- Prove2me | Theorems.hex_d8.hex_a1.Thm_ChachaPolyCt_ml2_allocMetaOk_v4
-- name    : ChachaPolyCt.ml2_allocMetaOk_v4
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:02:50.152803+00:00
-- url     : https://prove2.me/theorems/d8a14b2e-6742-56bf-9b5a-5cd78e1c664f
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — __malloc_alloc_meta as a constant-time internal call (fourth edition)
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath `ChachaPolyCt.ml2_allocSlotOk_v2` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2` and `AvailNotLazy` of bundle `Def_ChachaPolyCt_MInv_v4`.
--
--   `__malloc_alloc_meta` (`0x100bb2c`, called from `alloc_slot` at `0x100c0b8` and from `__libc_malloc_impl`'s individually mapped path at `0x100c99c`): returns a `struct meta` slot `m` (`x0`), its first 16 bytes zero, now in flight; the new pure state `w.st` only changes the `meta` supply (free ring, current `meta_area` page, reservations, program break, first-call initialization). A new `meta_area` page is carved only when the free ring and the current page are empty; then physical memory and, for a new reservation, address space are needed.
--
--   Fourth edition of `ChachaPolyCt.ml2_allocMetaOk_v3`, with one more postcondition conjunct: when a `meta` is ready at entry (`metaShort p.st 1 = false`: the call pops the free ring or carves the current page), the returned reservation list is the entry's and `metaAllocShift` is unchanged. The third edition's post leaves the returned reservation list unconstrained in that case, so `alloc_slot`'s nested-group path, which calls `alloc_meta` and then itself, cannot bound the size of the next reservation (`nextReserveBytes`) its inner call may need. The third edition follows from this one by dropping the conjunct.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's __malloc_alloc_meta as a constant-time internal call, fourth edition (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.ml2_allocMetaOk_v4 :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100c0bc#64, 0x100c9a0#64] InMain
        (Arm64Ct.kernelProgram k) 0x100bb2c#64
        (fun (p : MArgs) s =>
          Mng.StateInv p.st ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧ MSecPre env p s ∧
          StackOk p.stackLo allocMetaStack s ∧
          (metaShort p.st 1 = true →
            8192 ≤ s.physMemAvail ∧ 8192 ≤ p.B ∧ nextReserveBytes p.st ≤ p.B ∧
            VaRoom s.mem 1 p.B))
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          let m := s.regs.read 0
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MBody env p.L w.st w.rs (p.fl ++ [m]) s ∧
          MGrow p.st w.st p.rs w.rs (p.fl ++ [m]) s₀ s ∧
          MapGrowth s₀.mem s.mem (if metaShort p.st 1 then 1 else 0) p.B ∧
          AllocMetaSame p.st w.st ∧
          U64At s.mem m 0#64 ∧ U64At s.mem (m + 8#64) 0#64 ∧
          (∀ a, InMRegion w.st w.rs a → InMRegion p.st p.rs a ∨ s₀.mem.perm a = none) ∧
          (metaShort p.st 1 = false → w.rs = p.rs ∧ w.st.metaAllocShift = p.st.metaAllocShift)) := by
  sorry
