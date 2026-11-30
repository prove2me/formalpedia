-- Prove2me | Theorems.hex_b3.hex_4d.Thm_AesGcmKenc256_y_length_e256
-- name    : AesGcmKenc256.y_length_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:26.336329+00:00
-- url     : https://prove2.me/theorems/b34d6f8b-f9bd-580b-98bd-690ebc5e3735
-- title:
--   AesGcmKenc256.y_length_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem y_length_e256 {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.LG`, `AesGcmKenc256.Layout` and `AesGcmKenc256.LG.y` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.acc_step_e256`, `AesGcmKenc256.fr_memAt_write_e256`, `AesGcmKenc256.from_cc1_e256`, `AesGcmKenc256.from_cc3_e256`, `AesGcmKenc256.from_cc5_e256`, `AesGcmKenc256.from_cc7_e256`, `AesGcmKenc256.ghash_acc_e256`, `AesGcmKenc256.loop_run_e256`, `AesGcmKenc256.main_nonempty_e256`, `AesGcmKenc256.run_s7_e256` and `AesGcmKenc256.tail_run_fix_e256` of this split import it.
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

theorem y_length_e256 {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N := by
  sorry

end AesGcmKenc256
end
