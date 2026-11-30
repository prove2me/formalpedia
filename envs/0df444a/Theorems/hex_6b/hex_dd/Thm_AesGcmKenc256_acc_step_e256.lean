-- Prove2me | Theorems.hex_6b.hex_dd.Thm_AesGcmKenc256_acc_step_e256
-- name    : AesGcmKenc256.acc_step_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:37.199548+00:00
-- url     : https://prove2.me/theorems/6bddff89-3fe6-50fc-8647-b600cbba4895
-- title:
--   AesGcmKenc256.acc_step_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem acc_step_e256 {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j + 8 ≤ g.N)
--       (f : Nat → BitVec 128)
--       (hf : ∀ i, i < 8 → f i = blockOfBytes ((g.y.drop (16 * (j + i))).take 16)) :
--       G g.H (g.acc j) ((List.range 8).map f) = g.acc (j + 8)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmKenc256.LG`, `AesGcmKenc256.Layout`, `AesGcmKenc256.LG.acc` and `AesGcmKenc256.LG.y` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.seg_ghash_e256` of this split imports it.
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

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

theorem acc_step_e256 {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j + 8 ≤ g.N)
    (f : Nat → BitVec 128)
    (hf : ∀ i, i < 8 → f i = blockOfBytes ((g.y.drop (16 * (j + i))).take 16)) :
    G g.H (g.acc j) ((List.range 8).map f) = g.acc (j + 8) := by
  sorry

end AesGcmKenc256
end
