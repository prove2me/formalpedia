-- Prove2me | Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
-- name    : Q812Fr2.len_leBytes64_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:29:58.078003+00:00
-- url     : https://prove2.me/theorems/5895ca1a-eaf9-555c-9fb6-0fef3deba1e2
-- title:
--   Q812Fr2.len_leBytes64_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812Fr2`, with `open ChachaPolyCt Arm64 Mng`):
--
--   ```lean
--   theorem len_leBytes64_q837l (v : BitVec 64) : (leBytes64 v).length = 8
--   ```
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.keepF64i_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.mTailX_q837l`, `Q812AM3.mTail_q837l`, `Q812AM3.rM1_u64_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l`, `Q812AM3.slowM_q837l`, `Q812AM3.slowTail_q837l`, `Q812AM3.thr64_q837l`, `Q812AM3.u64_rwN_q837l`, `Q812AM3.u64_same_q837l`, `Q812AM3.u64_w64_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2

section

open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

theorem len_leBytes64_q837l (v : BitVec 64) : (leBytes64 v).length = 8 := by
  sorry

end Q812Fr2
end
