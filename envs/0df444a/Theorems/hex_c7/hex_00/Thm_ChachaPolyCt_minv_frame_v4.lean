-- Prove2me | Theorems.hex_c7.hex_00.Thm_ChachaPolyCt_minv_frame_v4
-- name    : ChachaPolyCt.minv_frame_v4
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T02:28:06.269732+00:00
-- url     : https://prove2.me/theorems/c70047af-cdda-5286-93f7-8c8b5ee9b087
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — MInv_v4 survives other code's work
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission: the `frame` clause of `HeapOk_v2` for the representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`).
--
--   **Statement.** For every environment `env`, live list `L`, numbers `R b n t` and states `s s'`: if `MInv_v4 env L R b n t s` and `HeapFrame env L s s'` (other code changed only bytes of live blocks, of `env.others` and of image statics other than the allocator's and the frozen ones, and kept every permission, the program break, the physical budget and the thread pointer), then `MInv_v4 env L R b n t s'`.
--
--   With `ChachaPolyCt.minv_init_v4` and the six call statements `ChachaPolyCt.minv_<call>Ok_v3`, it gives each `ChachaPolyCt.heapReach_<call>Ok_v2`.
--
--   Fourth edition of `ChachaPolyCt.minv_frame_v3`: the representation `MInv_v4` (bundle `Def_ChachaPolyCt_MInv_v4`) adds `AvailNotLazy`. Without it the allocating statements over `MInv_v3` can fail: a `meta_area` page not yet carved may be marked lazily freed, and such a page is not writable.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's representation MInv_v4 survives other code's work between calls (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4

open ChachaPolyCt

theorem ChachaPolyCt.minv_frame_v4 :
    ∀ env L R b n t s s', MInv_v4 env L R b n t s → HeapFrame env L s s' →
      MInv_v4 env L R b n t s' := by
  sorry
