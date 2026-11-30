-- Prove2me | Theorems.hex_4e.hex_b2.Thm_AesGcmKenc192_head_misc_e192
-- name    : AesGcmKenc192.head_misc_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:46.101722+00:00
-- url     : https://prove2.me/theorems/4eb278f6-dae8-5a01-a89d-5660535b5137
-- title:
--   AesGcmKenc192.head_misc_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`, `open HeadSeg in`):
--
--   ```lean
--   theorem head_misc_e192 (s : State) :
--       let s' := runI iHead s
--       s'.vregs.regs 19#5 = AesGcmFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
--         (s.mem.read128 (s.regs.regs 3#5))) ∧
--       s'.vregs.regs 26#5 = rk s 12 ∧ s'.vregs.regs 30#5 = hcN s 8 ∧ s'.vregs.regs 31#5 = fr_hone ∧
--       s'.mem = s.mem
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.rev64`, `AesGcmKenc192.ext8`, `AesGcmKenc192.rk` and `AesGcmKenc192.runI` (definitions bundle `Ke192B000` of this split); `AesGcmKenc192.fr_hone` and `AesGcmKenc192.iHead` (definitions bundle `Ke192B001` of this split); `AesGcmKenc192.hcN` (definitions bundle `Ke192B002` of this split).
--
--   **Used by.** The proof of `AesGcmKenc192.front_run_e192` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ef.hex_ff.Def_Ke192B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open HeadSeg in
theorem head_misc_e192 (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 19#5 = AesGcmFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
      (s.mem.read128 (s.regs.regs 3#5))) ∧
    s'.vregs.regs 26#5 = rk s 12 ∧ s'.vregs.regs 30#5 = hcN s 8 ∧ s'.vregs.regs 31#5 = fr_hone ∧
    s'.mem = s.mem := by
  sorry

end AesGcmKenc192
end
