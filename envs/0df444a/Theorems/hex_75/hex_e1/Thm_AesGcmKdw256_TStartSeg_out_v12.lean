-- Prove2me | Theorems.hex_75.hex_e1.Thm_AesGcmKdw256_TStartSeg_out_v12
-- name    : AesGcmKdw256.TStartSeg.out_v12
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:43:46.099106+00:00
-- url     : https://prove2.me/theorems/75e1c7b6-d0b8-5008-8d71-2adc3a99601d
-- title:
--   AesGcmKdw256.TStartSeg.out_v12 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256.TStartSeg`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw256`):
--
--   ```lean
--   theorem out_v12 (s : State) : (runI iTStart s).vregs.regs 12#5 =
--       ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ ((s.vregs.regs 28#5) ||| (s.vregs.regs 28#5)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.runI` and `AesGcmKdw256.iTStart` (definitions bundle `KdwB000` of this split).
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

theorem out_v12 (s : State) : (runI iTStart s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ ((s.vregs.regs 28#5) ||| (s.vregs.regs 28#5))) := by
  sorry

end AesGcmKdw256.TStartSeg
end
