-- Prove2me | Theorems.hex_59.hex_3d.Thm_AesGcmKdw256_Casc1Seg_agree_dd
-- name    : AesGcmKdw256.Casc1Seg.agree_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:25:06.615213+00:00
-- url     : https://prove2.me/theorems/593d528b-4a15-5222-bc2c-54e643b820ea
-- title:
--   AesGcmKdw256.Casc1Seg.agree_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256.Casc1Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256`):
--
--   ```lean
--   theorem agree_dd (s : State) : T.Agree s (runI iCasc1 s) sym
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.runI`, `AesGcmKdw256.iCasc1`, `AesGcmKdw.T.Agree` and `AesGcmKdw256.Casc1Seg.sym` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.Casc1Seg.out_flags_dd`, `AesGcmKdw256.Casc1Seg.out_mem_dd`, `AesGcmKdw256.Casc1Seg.out_v12_dd`, `AesGcmKdw256.Casc1Seg.out_v16_dd`, `AesGcmKdw256.Casc1Seg.out_v17_dd`, `AesGcmKdw256.Casc1Seg.out_v18_dd`, `AesGcmKdw256.Casc1Seg.out_v19_dd`, `AesGcmKdw256.Casc1Seg.out_v1_dd`, `AesGcmKdw256.Casc1Seg.out_v20_dd`, `AesGcmKdw256.Casc1Seg.out_v21_dd`, `AesGcmKdw256.Casc1Seg.out_v22_dd`, `AesGcmKdw256.Casc1Seg.out_v23_dd`, `AesGcmKdw256.Casc1Seg.out_v24_dd`, `AesGcmKdw256.Casc1Seg.out_v25_dd`, `AesGcmKdw256.Casc1Seg.out_v29_dd`, `AesGcmKdw256.Casc1Seg.out_v2_dd`, `AesGcmKdw256.Casc1Seg.out_v30_dd`, `AesGcmKdw256.Casc1Seg.out_v31_dd`, `AesGcmKdw256.Casc1Seg.out_v3_dd`, `AesGcmKdw256.Casc1Seg.out_v4_dd`, `AesGcmKdw256.Casc1Seg.out_v5_dd`, `AesGcmKdw256.Casc1Seg.out_v6_dd`, `AesGcmKdw256.Casc1Seg.out_v7_dd`, `AesGcmKdw256.Casc1Seg.out_v9_dd` and `AesGcmKdw256.casc1_step_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.Casc1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

theorem agree_dd (s : State) : T.Agree s (runI iCasc1 s) sym := by
  sorry

end AesGcmKdw256.Casc1Seg
end
