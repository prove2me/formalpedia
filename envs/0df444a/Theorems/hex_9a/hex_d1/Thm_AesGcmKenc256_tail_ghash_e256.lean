-- Prove2me | Theorems.hex_9a.hex_d1.Thm_AesGcmKenc256_tail_ghash_e256
-- name    : AesGcmKenc256.tail_ghash_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:39:27.077761+00:00
-- url     : https://prove2.me/theorems/9ad11ef2-5593-5aaa-a39d-7a2eea9add63
-- title:
--   AesGcmKenc256.tail_ghash_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 AesGcmFw`):
--
--   ```lean
--   theorem tail_ghash_e256 (s : State) :
--       (runI iTail s).vregs.regs 19#5 =
--         red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.accH`, `AesGcmKenc256.accL`, `AesGcmKenc256.accM`, `AesGcmKenc256.iTail` and `AesGcmKenc256.runI` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.mids`, `AesGcmKenc256.pows`, `AesGcmKenc256.red8` and `AesGcmKenc256.redc` (definitions bundle `Ke256B002` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.after_loop_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_24.hex_2c.Def_Ke256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem tail_ghash_e256 (s : State) :
    (runI iTail s).vregs.regs 19#5 =
      red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) := by
  sorry

end AesGcmKenc256
end
