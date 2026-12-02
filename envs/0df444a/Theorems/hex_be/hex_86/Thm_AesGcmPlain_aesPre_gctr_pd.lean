-- Prove2me | Theorems.hex_be.hex_86.Thm_AesGcmPlain_aesPre_gctr_pd
-- name    : AesGcmPlain.aesPre_gctr_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:01:19.931831+00:00
-- url     : https://prove2.me/theorems/be862ef0-ddbc-505b-8703-acf8ade9cb6d
-- title:
--   AesGcmPlain.aesPre_gctr_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem aesPre_gctr_pd (key : List (BitVec 8)) (hl : KeyLenOk key.length) (K : Nat → BitVec 128)
--       (hK : KeysOkN (rounds key.length) key K) (c c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (c ^^^ aesPre (rounds key.length) K (ctrW c0 j) ^^^ K (rounds key.length)) =
--         gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 c)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.KeysOkN`, `AesGcmPlain.aesPre` and `AesGcmPlain.ctrW` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.D128.out_blk_pd`, `AesGcmPlain.D192.out_blk_pd` and `AesGcmPlain.D256.out_blk_pd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem aesPre_gctr_pd (key : List (BitVec 8)) (hl : KeyLenOk key.length) (K : Nat → BitVec 128)
    (hK : KeysOkN (rounds key.length) key K) (c c0 : BitVec 128) (j : Nat) :
    leBytes 16 (c ^^^ aesPre (rounds key.length) K (ctrW c0 j) ^^^ K (rounds key.length)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 c) := by
  sorry

end AesGcmPlain
end
