-- Prove2me | Theorems.hex_b6.hex_7f.Thm_AesGcmKenc_y_block
-- name    : AesGcmKenc.y_block
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:42.957887+00:00
-- url     : https://prove2.me/theorems/b67f9ec6-6c9b-5445-8723-e866c545df03
-- title:
--   AesGcmKenc.y_block (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem y_block {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j < g.N) :
--       (g.y.drop (16 * j)).take 16 =
--         gctr g.key (incN j (blockOfBytes g.ivb)) ((g.x.drop (16 * j)).take 16)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc.LG`, `AesGcmKenc.Layout` and `AesGcmKenc.LG.y` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc_from_cc2`, `AesGcmKenc.from_cc3`, `AesGcmKenc.from_cc6`, `AesGcmKenc.front_run`, `AesGcmKenc.loop_run`, `AesGcmKenc.run_s6` and `AesGcmKenc.tail_run_fix` of this split import it.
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

theorem y_block {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j < g.N) :
    (g.y.drop (16 * j)).take 16 =
      gctr g.key (incN j (blockOfBytes g.ivb)) ((g.x.drop (16 * j)).take 16) := by
  sorry

end AesGcmKenc
end
