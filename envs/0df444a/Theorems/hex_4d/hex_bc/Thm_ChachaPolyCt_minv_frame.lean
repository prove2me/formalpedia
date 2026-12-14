-- Prove2me | Theorems.hex_4d.hex_bc.Thm_ChachaPolyCt_minv_frame
-- name    : ChachaPolyCt.minv_frame
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T10:46:52.182945+00:00
-- url     : https://prove2.me/theorems/4dbc143a-ce49-56bf-b784-4f5a0fae31e0
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv survives other code's work
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `frame` clause of `HeapOk_v2` for the representation `MInv` (bundle `Def_ChachaPolyCt_MInv`).
--
--   **Statement.** For every environment `env`, live list `L`, numbers `R b n t` and states `s s'`: if `MInv env L R b n t s` and `HeapFrame env L s s'` (other code changed only bytes of live blocks, of `env.others` and of image statics other than the allocator's and the frozen ones, and kept every permission, the program break, the physical budget and the thread pointer), then `MInv env L R b n t s'`.
--
--   With `ChachaPolyCt.minv_init` and the six call statements `ChachaPolyCt.minv_<call>Ok`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv survives other code's work between calls (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_af.hex_4e.Def_ChachaPolyCt_MInv

open ChachaPolyCt

theorem ChachaPolyCt.minv_frame :
    ∀ env L R b n t s s', MInv env L R b n t s → HeapFrame env L s s' →
      MInv env L R b n t s' := by
  sorry
