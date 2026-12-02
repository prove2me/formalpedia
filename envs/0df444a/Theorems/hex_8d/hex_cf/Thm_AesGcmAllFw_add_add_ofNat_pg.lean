-- Prove2me | Theorems.hex_8d.hex_cf.Thm_AesGcmAllFw_add_add_ofNat_pg
-- name    : AesGcmAllFw.add_add_ofNat_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:00.883769+00:00
-- url     : https://prove2.me/theorems/8dcf385b-c140-53f0-8bb9-5bc585da4895
-- title:
--   AesGcmAllFw.add_add_ofNat_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllFw`, with `open Arm64 Arm64.Obj`, `open AesGcmDebian (leBytes)`):
--
--   ```lean
--   theorem add_add_ofNat_pg (a : BitVec 64) (x y : Nat) :
--       a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y)
--   ```
--
--   **Used by.** The proofs of `AesGcmAllFw.canRead_slice_pg`, `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, `AesGcmPlain.E192.c1_step_pg`, `AesGcmPlain.E192.c2_step_pg`, `AesGcmPlain.E192.c3_step_pg`, `AesGcmPlain.E192.e192_core_pg`, `AesGcmPlain.E192.fb_step_pg`, `AesGcmPlain.E192.loop_run_pg`, `AesGcmPlain.E192.out_block_pg`, `AesGcmPlain.E192.tail_run_pg`, `AesGcmPlain.E192.tail_start_pg`, `AesGcmPlain.E192.tail_x5_pg`, `AesGcmPlain.E192.tc_start_pg`, `AesGcmPlain.E256.c1_step_pg`, `AesGcmPlain.E256.c2_step_pg`, `AesGcmPlain.E256.c3_step_pg`, `AesGcmPlain.E256.e256_core_pg`, `AesGcmPlain.E256.fb_step_pg`, `AesGcmPlain.E256.loop_step_pg`, `AesGcmPlain.E256.out_block_pg`, `AesGcmPlain.E256.tail_run_pg`, `AesGcmPlain.E256.tail_start_pg`, `AesGcmPlain.E256.tail_x5_pg`, `AesGcmPlain.E256.tc_start_pg`, `AesGcmPlain.end_mem_pg` and `AesGcmPlain.memAt_wb_pg` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem add_add_ofNat_pg (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  sorry

end AesGcmAllFw
end
