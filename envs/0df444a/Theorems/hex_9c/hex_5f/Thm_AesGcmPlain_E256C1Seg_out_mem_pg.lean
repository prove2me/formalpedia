-- Prove2me | Theorems.hex_9c.hex_5f.Thm_AesGcmPlain_E256C1Seg_out_mem_pg
-- name    : AesGcmPlain.E256C1Seg.out_mem_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:50:32.188656+00:00
-- url     : https://prove2.me/theorems/9c5f4192-0ac0-55de-87bf-26f2c859c94d
-- title:
--   AesGcmPlain.E256C1Seg.out_mem_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E256C1Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T`):
--
--   ```lean
--   theorem out_mem_pg (s : State) : (runI iE256C1 s).mem =
--       (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 5#5))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.iE256C1` and `AesGcmPlain.runI` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E256.c1_step_pg` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E256C1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem out_mem_pg (s : State) : (runI iE256C1 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 5#5)) := by
  sorry

end AesGcmPlain.E256C1Seg
end
