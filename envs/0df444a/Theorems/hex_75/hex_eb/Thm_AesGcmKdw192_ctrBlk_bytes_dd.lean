-- Prove2me | Theorems.hex_75.hex_eb.Thm_AesGcmKdw192_ctrBlk_bytes_dd
-- name    : AesGcmKdw192.ctrBlk_bytes_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:23:34.898605+00:00
-- url     : https://prove2.me/theorems/75eb4202-289d-5edb-91a2-0f7cf1a2eeb9
-- title:
--   AesGcmKdw192.ctrBlk_bytes_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem ctrBlk_bytes_dd (c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (ctrBlk c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw192.ctrBlk` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192.aes12_gctr_dd` and `AesGcmKdw192.fin_step_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem ctrBlk_bytes_dd (c0 : BitVec 128) (j : Nat) :
    leBytes 16 (ctrBlk c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0))) := by
  sorry

end AesGcmKdw192
end
