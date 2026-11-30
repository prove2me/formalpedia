-- Prove2me | Theorems.hex_8a.hex_66.Thm_AesGcmKdec_ctr_bytes_e192
-- name    : AesGcmKdec.ctr_bytes_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:44.78604+00:00
-- url     : https://prove2.me/theorems/8a66f708-29ac-5567-b688-5d02c495bf16
-- title:
--   AesGcmKdec.ctr_bytes_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdec`, with `open AesGcmDebian Sp80038D Fips197 AesGcmGh`):
--
--   ```lean
--   theorem ctr_bytes_e192 (i : Nat) (v : BitVec 128) :
--       leBytes 16 (rev32q (addTop (BitVec.ofNat 32 i) (rev32q v))) =
--         bytesOfBlock (incN i (blockOfBytes (leBytes 16 v)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdec.addTop` and `AesGcmKdec.rev32q` (definitions bundle `Ke192B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc192.aes12_gctr_e192`, `AesGcmKenc192.from_cc7_e192` and `AesGcmKenc192.run_s7_e192` of this split import it.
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
import Definitions.hex_a7.hex_b7.Def_Ke192B000

section

namespace AesGcmKdec

open AesGcmDebian Sp80038D Fips197 AesGcmGh

theorem ctr_bytes_e192 (i : Nat) (v : BitVec 128) :
    leBytes 16 (rev32q (addTop (BitVec.ofNat 32 i) (rev32q v))) =
      bytesOfBlock (incN i (blockOfBytes (leBytes 16 v))) := by
  sorry

end AesGcmKdec
end
