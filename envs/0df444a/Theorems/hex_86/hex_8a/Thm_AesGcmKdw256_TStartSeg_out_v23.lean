-- Prove2me | Theorems.hex_86.hex_8a.Thm_AesGcmKdw256_TStartSeg_out_v23
-- name    : AesGcmKdw256.TStartSeg.out_v23
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:44:09.554352+00:00
-- url     : https://prove2.me/theorems/868aa11c-a90c-5bab-b8ee-c43452bac0e4
-- title:
--   AesGcmKdw256.TStartSeg.out_v23 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256.TStartSeg`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw256`):
--
--   ```lean
--   theorem out_v23 (s : State) : (runI iTStart s).vregs.regs 23#5 =
--       (ext8 (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)) (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.ext8`, `AesGcmKdw.runI` and `AesGcmKdw256.iTStart` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.tstart_step` of this split imports it.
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

theorem out_v23 (s : State) : (runI iTStart s).vregs.regs 23#5 =
    (ext8 (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)) (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64))) := by
  sorry

end AesGcmKdw256.TStartSeg
end
