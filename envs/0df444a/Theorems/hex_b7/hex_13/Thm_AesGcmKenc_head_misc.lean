-- Prove2me | Theorems.hex_b7.hex_13.Thm_AesGcmKenc_head_misc
-- name    : AesGcmKenc.head_misc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:47.644523+00:00
-- url     : https://prove2.me/theorems/b713fc1e-984d-52bb-bd9f-62e02a7a1115
-- title:
--   AesGcmKenc.head_misc (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`, `open HeadSeg in`):
--
--   ```lean
--   theorem head_misc (s : State) :
--       let s' := runI iHead s
--       s'.vregs.regs 19#5 = AesGcmFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
--         (s.mem.read128 (s.regs.regs 3#5))) ∧
--       s'.vregs.regs 27#5 = rk s 10 ∧ s'.vregs.regs 30#5 = hcN s 8 ∧ s'.vregs.regs 31#5 = fr_hone ∧
--       s'.mem = s.mem
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.rev64`, `AesGcmKenc.ext8`, `AesGcmKenc.fr_hone`, `AesGcmKenc.hcN`, `AesGcmKenc.iHead`, `AesGcmKenc.rk` and `AesGcmKenc.runI` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc.front_run` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open HeadSeg in
theorem head_misc (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 19#5 = AesGcmFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
      (s.mem.read128 (s.regs.regs 3#5))) ∧
    s'.vregs.regs 27#5 = rk s 10 ∧ s'.vregs.regs 30#5 = hcN s 8 ∧ s'.vregs.regs 31#5 = fr_hone ∧
    s'.mem = s.mem := by
  sorry

end AesGcmKenc
end
