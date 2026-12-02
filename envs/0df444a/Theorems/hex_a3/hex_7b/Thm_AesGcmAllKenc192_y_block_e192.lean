-- Prove2me | Theorems.hex_a3.hex_7b.Thm_AesGcmAllKenc192_y_block_e192
-- name    : AesGcmAllKenc192.y_block_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:25:55.749155+00:00
-- url     : https://prove2.me/theorems/a37b2fb9-f1be-58b8-8067-f6383e18f0c7
-- title:
--   AesGcmAllKenc192.y_block_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 24 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc192`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem y_block_e192 {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j < g.N) :
--       (g.y.drop (16 * j)).take 16 =
--         gctr g.key (incN j (blockOfBytes g.ivb)) ((g.x.drop (16 * j)).take 16)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc192.LG`, `AesGcmAllKenc192.Layout` and `AesGcmAllKenc192.LG.y` (definitions bundle `Kd192B000` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc192.from_cc3_e192`, `AesGcmAllKenc192.loop_to_tail_e192`, `AesGcmAllKenc192.run_mid_e192`, `AesGcmAllKenc192.run_s7_e192` and `AesGcmAllKenc192.tail_run_fix_e192` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 24 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_02.hex_ee.Def_Kd192B000

section

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

theorem y_block_e192 {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j < g.N) :
    (g.y.drop (16 * j)).take 16 =
      gctr g.key (incN j (blockOfBytes g.ivb)) ((g.x.drop (16 * j)).take 16) := by
  sorry

end AesGcmAllKenc192
end
