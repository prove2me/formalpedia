-- Prove2me | Theorems.hex_d6.hex_91.Thm_AesGcmAllKenc_aes10_gctr_k128
-- name    : AesGcmAllKenc.aes10_gctr_k128
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:16:17.667551+00:00
-- url     : https://prove2.me/theorems/d691dc53-5507-5c46-91ac-746d00b4cdbe
-- title:
--   AesGcmAllKenc.aes10_gctr_k128 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 16 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc`, with `open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem aes10_gctr_k128 (key : List (BitVec 8)) (hk : key.length = 16) (K : Nat → BitVec 128)
--       (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (p ^^^ aes10 K (ctrBlk c0 j)) =
--         gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc.KeysOk`, `AesGcmAllKenc.aes10` and `AesGcmAllKenc.ctrBlk` (definitions bundle `Kd128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc.front_run_k128`, `AesGcmAllKenc.loop_run_k128` and `AesGcmAllKenc.run_mid_k128` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 16 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_41.hex_77.Def_Kd128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem aes10_gctr_k128 (key : List (BitVec 8)) (hk : key.length = 16) (K : Nat → BitVec 128)
    (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
    leBytes 16 (p ^^^ aes10 K (ctrBlk c0 j)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p) := by
  sorry

end AesGcmAllKenc
end
