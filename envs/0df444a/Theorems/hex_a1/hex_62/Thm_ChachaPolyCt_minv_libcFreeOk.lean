-- Prove2me | Theorems.hex_a1.hex_62.Thm_ChachaPolyCt_minv_libcFreeOk
-- name    : ChachaPolyCt.minv_libcFreeOk
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T12:23:42.230844+00:00
-- url     : https://prove2.me/theorems/a1627dae-307a-5776-9903-e8b9f258b0fd
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — __libc_free as a constant-time call over MInv
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: musl 1.2.5 mallocng's `__libc_free` (at `0x100b7d0` in the driver) meets the `free` contract of `HeapOk_v2` for a live block, for the concrete representation `MInv` (bundle `Def_ChachaPolyCt_MInv`), entered from any of the driver's calls to `free` or from `realloc`'s own call at `0x100cfac`.
--
--   **Statement.** For every kernel `k` with `KernelOk k` and every environment `env`: `CtCall` at `0x100b7d0`, with return addresses `returnSites freeAddr ++ [0x100cfb0]`, with precondition `HeapCallPre MInv env p` and `x0` the live block `e` at index `idx`, which holds no secret. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut`. Each run satisfies `HeapCallPost`, in which the block's bytes may change and it is released, and `MInv` holds again with `e` removed from the live list and its physical, mapping and byte costs refunded.
--
--   `free` (`b __libc_free`) reduces to this statement, and `realloc` releases a moved block through it.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's __libc_free as a constant-time call over the representation MInv (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv

open ChachaPolyCt

theorem ChachaPolyCt.minv_libcFreeOk :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites freeAddr ++ [0x100cfb0#64]) InMain
        (kernelProgram k) 0x100b7d0#64
        (fun (p : HeapArgs) s => HeapCallPre MInv env p s ∧
          ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
            ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
          HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
          MInv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
            (p.t + mapByteCost e.2) s) := by
  sorry
