-- Prove2me | Theorems.hex_5b.hex_15.Thm_AesGcmAllKenc256_Wr_perm_e256
-- name    : AesGcmAllKenc256.Wr.perm_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:05.3567+00:00
-- url     : https://prove2.me/theorems/5b1513c7-6d3f-54a7-9a32-9e98de9d021d
-- title:
--   AesGcmAllKenc256.Wr.perm_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem Wr.perm_e256 {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
--       (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.Wr`, `AesGcmAllKenc256.baseVal` and `AesGcmAllKenc256.Acc` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.Perm0` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256.chainBodyT_e256`, `AesGcmAllKenc256.from_cc1_e256`, `AesGcmAllKenc256.from_cc3_e256`, `AesGcmAllKenc256.from_cc5_e256`, `AesGcmAllKenc256.from_cc7_e256`, `AesGcmAllKenc256.front_run_e256`, `AesGcmAllKenc256.run_s1_e256`, `AesGcmAllKenc256.run_s3_e256`, `AesGcmAllKenc256.run_s5_e256` and `AesGcmAllKenc256.run_s7_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem Wr.perm_e256 {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := by
  sorry

end AesGcmAllKenc256
end
