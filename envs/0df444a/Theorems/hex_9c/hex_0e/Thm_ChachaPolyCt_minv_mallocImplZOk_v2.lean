-- Prove2me | Theorems.hex_9c.hex_0e.Thm_ChachaPolyCt_minv_mallocImplZOk_v2
-- name    : ChachaPolyCt.minv_mallocImplZOk_v2
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-14T12:53:12.049309+00:00
-- url     : https://prove2.me/theorems/9c0e040d-4a77-5701-bb1e-3feb94f44d87
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — __libc_malloc_impl over MInv_v2, fresh blocks zero
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission. This is `ChachaPolyCt.minv_mallocImplOk_v2` with a stronger postcondition: `MInvZ_v2` (bundle `Def_ChachaPolyCt_MInvZ_v2`) in place of `MInv_v2`. In addition, the returned block's bytes are zero when it lies in an individually mapped group or a trimmed single-slot group, which is what `calloc` relies on when `__malloc_allzerop` lets it skip `memset`.
--
--   **Statement.** For every kernel `k` with `KernelOk k` and every environment `env`: `CtCall` at `0x100c75c` (`__libc_malloc_impl`), with return addresses `returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c]`, with precondition `HeapCallPre MInv_v2 env p`, `x0 = req`, `1 ≤ req ≤ R` and the request's physical, mapping and byte costs within the credits. Two such entry states that agree outside the caller's secrets both return without fault, with constant-time equivalent traces, and at the return agree outside `heapSecOut`. Each run satisfies `HeapCallPost` and returns a `FreshBlock` `ptr` of `req` bytes, and `MInvZ_v2` holds with the block appended, each credit reduced by the request's cost, and `ZeroFresh` for `ptr` and `req`.
--
--   It gives `ChachaPolyCt.minv_mallocImplOk_v2` (drop `ZeroFresh`) and, with `memset`'s contract, `ChachaPolyCt.minv_callocOk_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), musl mallocng's __libc_malloc_impl as a constant-time call over the representation MInv_v2, returning fresh blocks of individually mapped and trimmed groups zero (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2

open ChachaPolyCt

theorem ChachaPolyCt.minv_mallocImplZOk_v2 :
    ∀ k, KernelOk k → ∀ env,
      Arm64Ct.CtCall ImageLoaded EnvOk EnvKept
        (returnSites mallocAddr ++ returnSites reallocAddr ++ [0x100cf8c#64]) InMain
        (kernelProgram k) 0x100c75c#64
        (fun (p : HeapArgs) s => HeapCallPre MInv_v2 env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
          1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
          mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
        (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
        (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
          let ptr := s.regs.read 0
          FreshBlock env.others p.L s.mem ptr p.req ∧
          MInvZ_v2 env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
            (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) ptr p.req s) := by
  sorry
