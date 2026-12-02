-- Prove2me | Theorems.hex_54.hex_26.Thm_AesGcmPlain_E128T3Seg_out_x12_pf
-- name    : AesGcmPlain.E128T3Seg.out_x12_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:11:33.198517+00:00
-- url     : https://prove2.me/theorems/54265928-6ba4-52b6-a87a-bb8fe100bd80
-- title:
--   AesGcmPlain.E128T3Seg.out_x12_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E128T3Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T`):
--
--   ```lean
--   theorem out_x12_pf (s : State) : (runI iE128T3 s).regs.regs 12#5 =
--       (subW (s.regs.regs 12#5) 0x001#12)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.iE128T3`, `AesGcmPlain.runI` and `AesGcmPlain.subW` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E128.tail_start_pf` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E128T3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem out_x12_pf (s : State) : (runI iE128T3 s).regs.regs 12#5 =
    (subW (s.regs.regs 12#5) 0x001#12) := by
  sorry

end AesGcmPlain.E128T3Seg
end
