-- Prove2me | Theorems.hex_7d.hex_2e.Thm_AesGcmKdw192_Casc2Seg_agree
-- name    : AesGcmKdw192.Casc2Seg.agree
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:23:40.843134+00:00
-- url     : https://prove2.me/theorems/7d2ef58a-4cc0-565a-9f41-6c7b0c5a8b1c
-- title:
--   AesGcmKdw192.Casc2Seg.agree (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192.Casc2Seg`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192`):
--
--   ```lean
--   theorem agree (s : State) : T.Agree s (runI iCasc2 s) sym
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.runI`, `AesGcmKdw192.iCasc2`, `AesGcmKdw.T.Agree` and `AesGcmKdw192.Casc2Seg.sym` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192.Casc2Seg.out_flags`, `AesGcmKdw192.Casc2Seg.out_mem`, `AesGcmKdw192.Casc2Seg.out_v1`, `AesGcmKdw192.Casc2Seg.out_v12`, `AesGcmKdw192.Casc2Seg.out_v16`, `AesGcmKdw192.Casc2Seg.out_v17`, `AesGcmKdw192.Casc2Seg.out_v18`, `AesGcmKdw192.Casc2Seg.out_v19`, `AesGcmKdw192.Casc2Seg.out_v20`, `AesGcmKdw192.Casc2Seg.out_v21`, `AesGcmKdw192.Casc2Seg.out_v22`, `AesGcmKdw192.Casc2Seg.out_v23`, `AesGcmKdw192.Casc2Seg.out_v24`, `AesGcmKdw192.Casc2Seg.out_v25`, `AesGcmKdw192.Casc2Seg.out_v29`, `AesGcmKdw192.Casc2Seg.out_v3`, `AesGcmKdw192.Casc2Seg.out_v30`, `AesGcmKdw192.Casc2Seg.out_v31`, `AesGcmKdw192.Casc2Seg.out_v4`, `AesGcmKdw192.Casc2Seg.out_v5`, `AesGcmKdw192.Casc2Seg.out_v6`, `AesGcmKdw192.Casc2Seg.out_v7`, `AesGcmKdw192.Casc2Seg.out_v9` and `AesGcmKdw192.casc2_step` of this split import it.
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

namespace AesGcmKdw192.Casc2Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem agree (s : State) : T.Agree s (runI iCasc2 s) sym := by
  sorry

end AesGcmKdw192.Casc2Seg
end
