-- Prove2me | Theorems.hex_c4.hex_b4.Thm_AesGcmAllKencMath_incN_eq_e256
-- name    : AesGcmAllKencMath.incN_eq_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:46:52.945584+00:00
-- url     : https://prove2.me/theorems/c4b4a53c-5a78-507f-9d0f-f87beda34a9a
-- title:
--   AesGcmAllKencMath.incN_eq_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKencMath`, with `open AesGcmDebian Sp80038D Fips197`):
--
--   ```lean
--   theorem incN_eq_e256 (n : Nat) (X : BitVec 128) :
--       incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n)
--   ```
--
--   **Used by.** The proof of `AesGcmAllKenc256.ctrBlk_bytes_e256` of this split imports it.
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

section

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197

theorem incN_eq_e256 (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  sorry

end AesGcmAllKencMath
end
