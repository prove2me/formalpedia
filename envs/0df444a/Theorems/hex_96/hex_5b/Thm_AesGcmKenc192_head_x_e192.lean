-- Prove2me | Theorems.hex_96.hex_5b.Thm_AesGcmKenc192_head_x_e192
-- name    : AesGcmKenc192.head_x_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:35.694361+00:00
-- url     : https://prove2.me/theorems/965b3d95-cd38-50d3-8f8b-678cbf97811c
-- title:
--   AesGcmKenc192.head_x_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem head_x_e192 (s : State) (r : BitVec 5) (h4 : r ≠ 4#5) (h5 : r ≠ 5#5) (h10 : r ≠ 10#5)
--       (h15 : r ≠ 15#5) : (runI iHead s).regs.regs r = s.regs.regs r
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.runI` (definitions bundle `Ke192B000` of this split); `AesGcmKenc192.iHead` (definitions bundle `Ke192B001` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc192.front_run_e192` and `AesGcmKenc192.renv_of_e192` of this split import it.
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
import Definitions.hex_a7.hex_b7.Def_Ke192B000
import Definitions.hex_fb.hex_ba.Def_Ke192B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem head_x_e192 (s : State) (r : BitVec 5) (h4 : r ≠ 4#5) (h5 : r ≠ 5#5) (h10 : r ≠ 10#5)
    (h15 : r ≠ 15#5) : (runI iHead s).regs.regs r = s.regs.regs r := by
  sorry

end AesGcmKenc192
end
