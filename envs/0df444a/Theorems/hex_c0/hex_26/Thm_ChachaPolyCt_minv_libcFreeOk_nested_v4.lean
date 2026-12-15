-- Prove2me | Theorems.hex_c0.hex_26.Thm_ChachaPolyCt_minv_libcFreeOk_nested_v4
-- name    : ChachaPolyCt.minv_libcFreeOk_nested_v4
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T02:28:06.515999+00:00
-- url     : https://prove2.me/theorems/c0261c9d-a402-564d-b245-2df63c9988e7
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — __libc_free over MInv_v4, entered from free or realloc
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. This is the contract of `__libc_free` (`0x100b7d0`; `free` branches to it) over the third-edition representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`), with `heapStackNeed - 256` stack bytes required, so that it applies both where `free` enters it and where `realloc` calls `__libc_free` after pushing an 80-byte frame within its own `heapStackNeed` bytes.
--
--   **Statement.** For every kernel `k` with `KernelOk k` and every environment `env`: `CtCall` at `0x100b7d0`, with return addresses `returnSites freeAddr ++ [0x100cfb0]`. The precondition is `HeapCallPre MInv_v4 env p` with stack need `heapStackNeed - 256`, and `x0` is the live block `e` at index `idx`, which holds no secret. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut`. Each run satisfies `HeapCallPost`, in which the block's bytes may change and it is released, and `MInv_v4` holds with `e` removed and its costs refunded.
--
--   It is what the proofs of `free` and `realloc` over `MInv_v4` call.
--
--   Fourth edition of `ChachaPolyCt.minv_libcFreeOk_nested_v3`: the representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`) adds `AvailNotLazy`. Without it the allocating statements over `MInv_v3` can fail: a `meta_area` page not yet carved may be marked lazily freed, and such a page is not writable.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's __libc_free as a constant-time call over MInv_v4, with 256 bytes less stack than heapStackNeed (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.minv_libcFreeOk_nested_v4 :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites freeAddr ++ [0x100cfb0#64]) InMain
        (kernelProgram k) 0x100b7d0#64
        (fun (p : HeapArgs) s => (MInv_v4 env p.L p.R p.b p.n p.t s ∧
          (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧ ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
          StackOk p.stackLo (heapStackNeed - 256) s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a) ∧
          ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
          HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
          MInv_v4 env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
            (p.t + mapByteCost e.2) s) := by
  sorry
