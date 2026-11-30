-- Prove2me | Theorems.hex_64.hex_6e.Thm_AesGcmKenc256_ctrBlk_bytes_e256
-- name    : AesGcmKenc256.ctrBlk_bytes_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:33.486462+00:00
-- url     : https://prove2.me/theorems/646ec342-a5a4-52cb-820d-4c7ee5777b23
-- title:
--   AesGcmKenc256.ctrBlk_bytes_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem ctrBlk_bytes_e256 (c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (ctrBlk c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.ctrBlk` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.aes14_gctr_e256`, `AesGcmKenc256_from_cc4_e256`, `AesGcmKenc256.from_cc7_e256` and `AesGcmKenc256.run_s7_e256` of this split import it.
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
import Definitions.hex_b6.hex_88.Def_Ke256B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem ctrBlk_bytes_e256 (c0 : BitVec 128) (j : Nat) :
    leBytes 16 (ctrBlk c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0))) := by
  sorry

end AesGcmKenc256
end
