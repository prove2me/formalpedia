-- Prove2me | Theorems.hex_58.hex_2d.Thm_AesGcmKdw256_TStartSeg_agree
-- name    : AesGcmKdw256.TStartSeg.agree
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:43:44.82706+00:00
-- url     : https://prove2.me/theorems/582dba9f-c870-5f03-b96c-550f41d12294
-- title:
--   AesGcmKdw256.TStartSeg.agree (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256.TStartSeg`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw256`):
--
--   ```lean
--   theorem agree (s : State) : T.Agree s (runI iTStart s) sym
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.runI`, `AesGcmKdw256.iTStart`, `AesGcmKdw.T.Agree` and `AesGcmKdw256.TStartSeg.sym` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.TStartSeg.out_flags`, `AesGcmKdw256.TStartSeg.out_mem`, `AesGcmKdw256.TStartSeg.out_v1`, `AesGcmKdw256.TStartSeg.out_v12`, `AesGcmKdw256.TStartSeg.out_v16`, `AesGcmKdw256.TStartSeg.out_v2`, `AesGcmKdw256.TStartSeg.out_v20`, `AesGcmKdw256.TStartSeg.out_v21`, `AesGcmKdw256.TStartSeg.out_v22`, `AesGcmKdw256.TStartSeg.out_v23`, `AesGcmKdw256.TStartSeg.out_v24`, `AesGcmKdw256.TStartSeg.out_v25`, `AesGcmKdw256.TStartSeg.out_v29`, `AesGcmKdw256.TStartSeg.out_v3`, `AesGcmKdw256.TStartSeg.out_v30`, `AesGcmKdw256.TStartSeg.out_v31`, `AesGcmKdw256.TStartSeg.out_v4`, `AesGcmKdw256.TStartSeg.out_v5`, `AesGcmKdw256.TStartSeg.out_v6`, `AesGcmKdw256.TStartSeg.out_v7`, `AesGcmKdw256.TStartSeg.out_v9`, `AesGcmKdw256.TStartSeg.out_x0`, `AesGcmKdw256.TStartSeg.out_x5` and `AesGcmKdw256.tstart_step` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256.TStartSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw256

theorem agree (s : State) : T.Agree s (runI iTStart s) sym := by
  sorry

end AesGcmKdw256.TStartSeg
end
