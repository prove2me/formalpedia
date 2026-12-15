-- Prove2me | Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
-- name    : Q772.Wrote.isRw_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:33.057716+00:00
-- url     : https://prove2.me/theorems/87c1d6cc-4b8c-5e14-9ffd-03193c1abc32
-- title:
--   Q772.Wrote.isRw_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem Wrote.isRw_q837l {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
--       (hx : IsRw m x) : IsRw m' x
--   ```
--
--   **Definitions.** The statement is written with `Q772.Wrote` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, `Q772.Wrote.w64_q837l`, `Q812AM3.fM_rwN_q837l`, `Q812AM3.fM_wrote_q837l`, `Q812AM3.keepF64i_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.rM1_u64_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l`, `Q812AM3.slowM_q837l`, `Q812AM3.slowTail_q837l`, `Q812AM3.thr64_q837l`, `Q812AM3.u64_w64_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_80.hex_40.Def_Q837L000

section

open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.isRw_q837l {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := by
  sorry

end Q772
end
