-- Prove2me | Theorems.hex_bc.hex_05.Thm_AesGcmAllKenc256_Stage6Seg_out_mem_e256
-- name    : AesGcmAllKenc256.Stage6Seg.out_mem_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:52:16.013149+00:00
-- url     : https://prove2.me/theorems/bc056e84-a82d-5180-96d7-0e5fb835f0a2
-- title:
--   AesGcmAllKenc256.Stage6Seg.out_mem_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256.Stage6Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T`):
--
--   ```lean
--   theorem out_mem_e256 (s : State) : (runI iStage6 s).mem =
--       (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.iStage6` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256.from_cc5_e256` and `AesGcmAllKenc256.run_s5_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

theorem out_mem_e256 (s : State) : (runI iStage6 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  sorry

end AesGcmAllKenc256.Stage6Seg
end
