-- Prove2me | Theorems.hex_93.hex_f7.Thm_ChachaPolyCt_ml2_groupCount
-- name    : ChachaPolyCt.ml2_groupCount
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T22:09:13.444996+00:00
-- url     : https://prove2.me/theorems/93f7da97-6a99-5bb6-97fb-47cad339e4e7
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, heap — the number of groups is at most 48 per live block plus 48
-- statement:
--   A step of milestone M1 (`ChachaPolyCt.exists_heapOk_v2`) of the BoringSSL ChaCha20-Poly1305 constant-time mission, beneath the core statements `ChachaPolyCt.minv_mallocImplZOk_nested_v3` and `ChachaPolyCt.minv_libcFreeOk_nested_v3` (musl 1.2.5 mallocng), over the level-2 vocabulary of bundle `Def_ChachaPolyCt_ML2`.
--
--   At most 48 groups per live block and 48 more: every non-empty group is the group of a user block or one of its at most 47 ancestors (a nested group is never empty, and `nestingDepth + sc ≤ 47`), and the empty groups are top-level slotted groups, one per class.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), a bound on the number of mallocng groups (a step of the proof of ChachaPolyCt.exists_heapOk_v2)

import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

open ChachaPolyCt

theorem ChachaPolyCt.ml2_groupCount :
    ∀ (L : Live) (st : Mng.MallocngState),
      Mng.StateInv st → MExtraInv st → MAbs st L →
      st.groups.length ≤ 48 * L.length + 48 := by
  sorry
