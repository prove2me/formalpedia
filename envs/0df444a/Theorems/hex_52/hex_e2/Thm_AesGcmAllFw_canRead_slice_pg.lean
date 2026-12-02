-- Prove2me | Theorems.hex_52.hex_e2.Thm_AesGcmAllFw_canRead_slice_pg
-- name    : AesGcmAllFw.canRead_slice_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:55.855878+00:00
-- url     : https://prove2.me/theorems/52e2a088-e5f3-5e3b-b69b-c7b6385da6cf
-- title:
--   AesGcmAllFw.canRead_slice_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllFw`, with `open Arm64 Arm64.Obj`, `open AesGcmDebian (leBytes)`):
--
--   ```lean
--   theorem canRead_slice_pg {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
--       (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.Readable` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, `AesGcmPlain.E192.c1_step_pg`, `AesGcmPlain.E192.c2_step_pg`, `AesGcmPlain.E192.c3_step_pg`, `AesGcmPlain.E192.fb_step_pg`, `AesGcmPlain.E192.loop_run_pg`, `AesGcmPlain.E192.tail_start_pg`, `AesGcmPlain.E256.c1_step_pg`, `AesGcmPlain.E256.c2_step_pg`, `AesGcmPlain.E256.c3_step_pg`, `AesGcmPlain.E256.fb_step_pg`, `AesGcmPlain.E256.loop_step_pg` and `AesGcmPlain.E256.tail_start_pg` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem canRead_slice_pg {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  sorry

end AesGcmAllFw
end
