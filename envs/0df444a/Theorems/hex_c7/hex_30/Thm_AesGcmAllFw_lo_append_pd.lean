-- Prove2me | Theorems.hex_c7.hex_30.Thm_AesGcmAllFw_lo_append_pd
-- name    : AesGcmAllFw.lo_append_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:47:52.171205+00:00
-- url     : https://prove2.me/theorems/c730859c-f1a1-5daa-a9b5-a1bbab26420e
-- title:
--   AesGcmAllFw.lo_append_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllFw`, with `open Arm64 Arm64.Obj`):
--
--   ```lean
--   theorem lo_append_pd (a b : BitVec 64) : lo (a ++ b) = b
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.lo` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, `AesGcmPlain.D128.c1_step_pd`, `AesGcmPlain.D128.c2_step_pd`, `AesGcmPlain.D128.c3_step_pd`, `AesGcmPlain.D128.d128_core_pd`, `AesGcmPlain.D128.fb_step_pd`, `AesGcmPlain.D128.fin_ghash_pd`, `AesGcmPlain.D128.fin_step_pd`, `AesGcmPlain.D128.hl_ghash_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.loop_ghash_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D128.stp_128_pd`, `AesGcmPlain.D128.tc_start_pd`, `AesGcmPlain.D192.c1_step_pd`, `AesGcmPlain.D192.c2_step_pd`, `AesGcmPlain.D192.d192_core_pd`, `AesGcmPlain.D192.fb_step_pd`, `AesGcmPlain.D192.fin_ghash_pd`, `AesGcmPlain.D192.fin_step_pd`, `AesGcmPlain.D192.hl_ghash_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D192.stp_128_pd`, `AesGcmPlain.D192.tail_run_pd`, `AesGcmPlain.D192.tc_start_pd`, `AesGcmPlain.D256.c1_step_pd`, `AesGcmPlain.D256.c2_step_pd`, `AesGcmPlain.D256.d256_core_pd`, `AesGcmPlain.D256.fb_step_pd`, `AesGcmPlain.D256.fin_ghash_pd`, `AesGcmPlain.D256.fin_step_pd`, `AesGcmPlain.D256.hl_ghash_pd`, `AesGcmPlain.D256.loop_run_pd`, `AesGcmPlain.D256.mid_run_pd`, `AesGcmPlain.D256.tail_run_pd`, `AesGcmPlain.D256.tc_start_pd`, `AesGcmPlain.blkOf_bytes_pd` and `AesGcmPlain.rev64_rev64_pd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append_pd (a b : BitVec 64) : lo (a ++ b) = b := by
  sorry

end AesGcmAllFw
end
