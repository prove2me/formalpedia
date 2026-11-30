-- Prove2me | Theorems.hex_8b.hex_7f.Thm_AesGcmKenc256_dBody_e256
-- name    : AesGcmKenc256.dBody_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:33.546159+00:00
-- url     : https://prove2.me/theorems/8b7f8e19-7ef6-5d4e-b3c7-f65f0fa36577
-- title:
--   AesGcmKenc256.dBody_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem dBody_e256 : wBody.map decode = iBody.map some
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.iBody` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.wBody` (definitions bundle `Ke256B001` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.loop_run_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Definitions.hex_55.hex_2d.Def_Ke256B001

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem dBody_e256 : wBody.map decode = iBody.map some := by
  sorry

end AesGcmKenc256
end
