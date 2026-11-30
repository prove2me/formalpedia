-- Prove2me | Theorems.hex_9e.hex_1b.Thm_AesGcmKdec_incN_eq_e256
-- name    : AesGcmKdec.incN_eq_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:29:46.858298+00:00
-- url     : https://prove2.me/theorems/9e1bb64e-4aec-5ded-8b78-5027de94785e
-- title:
--   AesGcmKdec.incN_eq_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdec`, with `open AesGcmDebian Sp80038D Fips197`):
--
--   ```lean
--   theorem incN_eq_e256 (n : Nat) (X : BitVec 128) :
--       incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n)
--   ```
--
--   **Used by.** The proof of `AesGcmKenc256.ctrBlk_bytes_e256` of this split imports it.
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

section

namespace AesGcmKdec

open AesGcmDebian Sp80038D Fips197

theorem incN_eq_e256 (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  sorry

end AesGcmKdec
end
