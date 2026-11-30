-- Prove2me | Theorems.hex_94.hex_71.Thm_AesGcmKenc256_load_ct_e256
-- name    : AesGcmKenc256.load_ct_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:39:19.097675+00:00
-- url     : https://prove2.me/theorems/94716034-2be2-5f5d-8329-5e3a66160fb6
-- title:
--   AesGcmKenc256.load_ct_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`, `open LoadSeg in`):
--
--   ```lean
--   theorem load_ct_e256 (s : State) :
--       let s' := runI iLoad s
--       s'.vregs.regs 8#5 = lct s 0 ∧ s'.vregs.regs 9#5 = lct s 1 ∧ s'.vregs.regs 10#5 = lct s 2 ∧
--       s'.vregs.regs 11#5 = lct s 3 ∧ s'.vregs.regs 12#5 = lct s 4 ∧ s'.vregs.regs 13#5 = lct s 5 ∧
--       s'.vregs.regs 14#5 = lct s 6 ∧ s'.vregs.regs 15#5 = lct s 7
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.iLoad` and `AesGcmKenc256.runI` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.lct` (definitions bundle `Ke256B002` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.run_mid_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_24.hex_2c.Def_Ke256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open LoadSeg in
theorem load_ct_e256 (s : State) :
    let s' := runI iLoad s
    s'.vregs.regs 8#5 = lct s 0 ∧ s'.vregs.regs 9#5 = lct s 1 ∧ s'.vregs.regs 10#5 = lct s 2 ∧
    s'.vregs.regs 11#5 = lct s 3 ∧ s'.vregs.regs 12#5 = lct s 4 ∧ s'.vregs.regs 13#5 = lct s 5 ∧
    s'.vregs.regs 14#5 = lct s 6 ∧ s'.vregs.regs 15#5 = lct s 7 := by
  sorry

end AesGcmKenc256
end
