-- Prove2me | Theorems.hex_b9.hex_cc.Thm_AesGcmAllKenc256_aes14_gctr_e256
-- name    : AesGcmAllKenc256.aes14_gctr_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:53:32.207673+00:00
-- url     : https://prove2.me/theorems/b9cccf9b-4886-5d93-92cf-23358649ea00
-- title:
--   AesGcmAllKenc256.aes14_gctr_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem aes14_gctr_e256 (key : List (BitVec 8)) (hk : key.length = 32) (K : Nat → BitVec 128)
--       (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (p ^^^ aes14 K (ctrBlk c0 j)) =
--         gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.KeysOk`, `AesGcmAllKenc256.aes14` and `AesGcmAllKenc256.ctrBlk` (definitions bundle `Kd256B000` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256_after_loop_e256`, `AesGcmAllKenc256.front_run_e256`, `AesGcmAllKenc256.loop_run_e256`, `AesGcmAllKenc256_loop_to_tail_e256` and `AesGcmAllKenc256.run_mid_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_06.hex_8b.Def_Kd256B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem aes14_gctr_e256 (key : List (BitVec 8)) (hk : key.length = 32) (K : Nat → BitVec 128)
    (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
    leBytes 16 (p ^^^ aes14 K (ctrBlk c0 j)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p) := by
  sorry

end AesGcmAllKenc256
end
