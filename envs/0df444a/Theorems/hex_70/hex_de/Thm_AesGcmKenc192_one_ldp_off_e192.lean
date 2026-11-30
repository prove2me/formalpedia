-- Prove2me | Theorems.hex_70.hex_de.Thm_AesGcmKenc192_one_ldp_off_e192
-- name    : AesGcmKenc192.one_ldp_off_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:42.287138+00:00
-- url     : https://prove2.me/theorems/70de8a59-3138-5f3d-a24f-413496208f63
-- title:
--   AesGcmKenc192.one_ldp_off_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem one_ldp_off_e192 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
--       (hn : n ∈ B) (h31 : n ≠ 31#5) :
--       One B (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) d d
--         [⟨some n, d n + off.toNat, 16, false⟩, ⟨some n, d n + off.toNat + 16, 16, false⟩]
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.Acc` and `AesGcmKenc192.One` (definitions bundle `Ke192B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc192.chainBodyT_e192`, `AesGcmKenc192.chainTailT_e192`, `AesGcmKenc192.reachHead_e192` and `AesGcmKenc192.tail_run_fix_e192` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000

section

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem one_ldp_off_e192 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 16, false⟩, ⟨some n, d n + off.toNat + 16, 16, false⟩] := by
  sorry

end AesGcmKenc192
end
