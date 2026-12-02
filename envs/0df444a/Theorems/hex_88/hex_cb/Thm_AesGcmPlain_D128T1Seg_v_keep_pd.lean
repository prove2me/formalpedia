-- Prove2me | Theorems.hex_88.hex_cb.Thm_AesGcmPlain_D128T1Seg_v_keep_pd
-- name    : AesGcmPlain.D128T1Seg.v_keep_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:50:50.144394+00:00
-- url     : https://prove2.me/theorems/88cb30d2-11e6-5bcc-9b62-2c3ba3ba1aee
-- title:
--   AesGcmPlain.D128T1Seg.v_keep_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D128T1Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T`):
--
--   ```lean
--   theorem v_keep_pd (s : State) (r : BitVec 5) (h : r ∉ ([2#5, 3#5, 9#5, 10#5, 11#5] : List (BitVec 5))) :
--       (runI iD128T1 s).vregs.regs r = s.vregs.regs r
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.iD128T1` and `AesGcmPlain.runI` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D128.tail_start_pd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128T1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem v_keep_pd (s : State) (r : BitVec 5) (h : r ∉ ([2#5, 3#5, 9#5, 10#5, 11#5] : List (BitVec 5))) :
    (runI iD128T1 s).vregs.regs r = s.vregs.regs r := by
  sorry

end AesGcmPlain.D128T1Seg
end
