-- Prove2me | Theorems.hex_66.hex_cc.Thm_ChachaPolyCt_ml2_vaRoomGap
-- name    : ChachaPolyCt.ml2_vaRoomGap
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:09:13.397886+00:00
-- url     : https://prove2.me/theorems/66cc082b-baf3-5c6e-b8c2-7675d18856e4
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — room for a mapping gives a valid mmap placement
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v3` and `ChachaPolyCt.minv_libcFreeOk_nested_v3` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2`.
--
--   With room for one more mapping of `B` bytes, a non-fixed `mmap` (or `mremap` move) of a page-aligned length up to `B` has a valid placement: the model's no-gap `OutOfMemory` cannot happen.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), address-space room gives a valid mmap placement (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

open ChachaPolyCt

theorem ChachaPolyCt.ml2_vaRoomGap :
    ∀ (m : Arm64.Memory) (k B size : Nat), VaRoom m (k + 1) B →
      0 < size → size % 4096 = 0 → size ≤ B →
      ∃ base, Arm64.ValidMmapAddr m base size := by
  sorry
