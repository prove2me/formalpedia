-- Prove2me | Theorems.hex_b1.hex_c6.Thm_ChachaPolyCt_minv_frame_v2
-- name    : ChachaPolyCt.minv_frame_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T12:33:32.99523+00:00
-- url     : https://prove2.me/theorems/b1c66557-179c-5cbe-a302-e6e5d3738abf
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv_v2 survives other code's work
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `frame` clause of `HeapOk_v2` for the representation `MInv_v2` (bundle `Def_ChachaPolyCt_MInv_v2`).
--
--   **Statement.** For every environment `env`, live list `L`, numbers `R b n t` and states `s s'`: if `MInv_v2 env L R b n t s` and `HeapFrame env L s s'` (other code changed only bytes of live blocks, of `env.others` and of image statics other than the allocator's and the frozen ones, and kept every permission, the program break, the physical budget and the thread pointer), then `MInv_v2 env L R b n t s'`.
--
--   With `ChachaPolyCt.minv_init_v2` and the six call statements `ChachaPolyCt.minv_<call>Ok_v2`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv_v2 survives other code's work between calls (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

open ChachaPolyCt

theorem ChachaPolyCt.minv_frame_v2 :
    ∀ env L R b n t s s', MInv_v2 env L R b n t s → HeapFrame env L s s' →
      MInv_v2 env L R b n t s' := by
  sorry
