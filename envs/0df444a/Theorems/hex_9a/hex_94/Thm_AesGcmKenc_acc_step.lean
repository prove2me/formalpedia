-- Prove2me | Theorems.hex_9a.hex_94.Thm_AesGcmKenc_acc_step
-- name    : AesGcmKenc.acc_step
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:34.153607+00:00
-- url     : https://prove2.me/theorems/9a940be5-ff3f-57f2-8350-a47ce66aafc2
-- title:
--   AesGcmKenc.acc_step (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem acc_step {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j + 8 ≤ g.N)
--       (f : Nat → BitVec 128)
--       (hf : ∀ i, i < 8 → f i = blockOfBytes ((g.y.drop (16 * (j + i))).take 16)) :
--       G g.H (g.acc j) ((List.range 8).map f) = g.acc (j + 8)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmKenc.LG`, `AesGcmKenc.Layout`, `AesGcmKenc.LG.acc` and `AesGcmKenc.LG.y` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc.seg_ghash` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

theorem acc_step {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j + 8 ≤ g.N)
    (f : Nat → BitVec 128)
    (hf : ∀ i, i < 8 → f i = blockOfBytes ((g.y.drop (16 * (j + i))).take 16)) :
    G g.H (g.acc j) ((List.range 8).map f) = g.acc (j + 8) := by
  sorry

end AesGcmKenc
end
