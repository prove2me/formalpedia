-- Prove2me | Theorems.hex_8b.hex_14.Thm_ChachaPolyCt_ml2_physRoom
-- name    : ChachaPolyCt.ml2_physRoom
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:09:13.546652+00:00
-- url     : https://prove2.me/theorems/8b14da79-480e-5fa9-83db-bf270312619a
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — physical memory left at a malloc entry
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v3` and `ChachaPolyCt.minv_libcFreeOk_nested_v3` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2`.
--
--   Physical memory at a `malloc` entry: the representation's conservation `Bh + 2^24 + vaReserveBytes Nh ≤ physMemAvail + mPhys st`, with the allocator's groups weighing at most their live blocks' costs plus 48 retained groups and its `meta_area` pages bounded by `Nh`, leaves the request's cost and one more `meta_area` page (and the brk guard's transient page).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the physical memory left at a malloc entry (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

open ChachaPolyCt

theorem ChachaPolyCt.ml2_physRoom :
    ∀ (L : Live) (R b n t : Nat) (st : Mng.MallocngState) (rs : List (BitVec 64 × Nat))
      (s : Arm64.State),
      Mng.StateInv st → MExtraInv st → MAbs st L → MetaAccounted st →
      MAcct L R b n t st rs s →
      ∀ req, mallocPhysCost req ≤ b → mallocPhysCost req + 8192 ≤ s.physMemAvail := by
  sorry
