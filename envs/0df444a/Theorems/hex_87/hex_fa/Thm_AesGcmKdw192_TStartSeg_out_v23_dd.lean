-- Prove2me | Theorems.hex_87.hex_fa.Thm_AesGcmKdw192_TStartSeg_out_v23_dd
-- name    : AesGcmKdw192.TStartSeg.out_v23_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:22:21.585428+00:00
-- url     : https://prove2.me/theorems/87fa5977-b4e8-51c6-903b-71a6024b5b44
-- title:
--   AesGcmKdw192.TStartSeg.out_v23_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192.TStartSeg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192`):
--
--   ```lean
--   theorem out_v23_dd (s : State) : (runI iTStart s).vregs.regs 23#5 =
--       (ext8 (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)) (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.ext8`, `AesGcmKdw.runI` and `AesGcmKdw192.iTStart` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw192.tstart_step_dd` of this split imports it.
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

namespace AesGcmKdw192.TStartSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem out_v23_dd (s : State) : (runI iTStart s).vregs.regs 23#5 =
    (ext8 (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)) (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64))) := by
  sorry

end AesGcmKdw192.TStartSeg
end
