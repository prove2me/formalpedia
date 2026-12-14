-- Prove2me | Theorems.hex_c1.hex_4f.Thm_ChachaPolyCt_minv_init
-- name    : ChachaPolyCt.minv_init
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T10:46:50.986239+00:00
-- url     : https://prove2.me/theorems/c14f9e5d-32e9-5e80-8896-770efcab11df
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv holds at a start state
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `init` clause of `HeapOk_v2` for the representation `MInv` (bundle `Def_ChachaPolyCt_MInv`).
--
--   **Statement.** For every environment `env`, state `s` and numbers `R b n t I T`: if `HeapInit s` and `HeapEnvOk_v2 env s` hold, `b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail`, the mapped bytes of `s` below 2^48 lie in at most `I` intervals of total length at most `T` (`MappedWithin`), and `HeapVaFits R n t I T`, then `MInv env [] R b n t s`.
--
--   With `ChachaPolyCt.minv_frame` and the six call statements `ChachaPolyCt.minv_<call>Ok`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2` (the reachable states satisfy `MInv`).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv holds at a start state (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv

open ChachaPolyCt

theorem ChachaPolyCt.minv_init :
    ∀ env s R b n t I T, HeapInit s → HeapEnvOk_v2 env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T → MInv env [] R b n t s := by
  sorry
