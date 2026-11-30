-- Prove2me | Theorems.hex_64.hex_6b.Thm_AesGcmKenc256_fr_xi_block_e256
-- name    : AesGcmKenc256.fr_xi_block_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:34.968327+00:00
-- url     : https://prove2.me/theorems/646b22ff-6cc7-53f5-bf7d-3e7d5c3c847f
-- title:
--   AesGcmKenc256.fr_xi_block_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem fr_xi_block_e256 (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) :
--       AesGcmFw.rev64 (ext8 (m0.read128 g.xiP) (m0.read128 g.xiP)) = g.acc 0
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.Readable`, `AesGcmFw.rev64`, `AesGcmKenc256.LG`, `AesGcmKenc256.ext8` and `AesGcmKenc256.LG.acc` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.run_mid_e256` of this split imports it.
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

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem fr_xi_block_e256 (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) :
    AesGcmFw.rev64 (ext8 (m0.read128 g.xiP) (m0.read128 g.xiP)) = g.acc 0 := by
  sorry

end

end AesGcmKenc256
end
