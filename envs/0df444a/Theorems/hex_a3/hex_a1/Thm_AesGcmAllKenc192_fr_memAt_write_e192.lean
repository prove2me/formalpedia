-- Prove2me | Theorems.hex_a3.hex_a1.Thm_AesGcmAllKenc192_fr_memAt_write_e192
-- name    : AesGcmAllKenc192.fr_memAt_write_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:25:30.373662+00:00
-- url     : https://prove2.me/theorems/a3a1d993-4ff5-5df5-b0b8-008cdbaf2fc3
-- title:
--   AesGcmAllKenc192.fr_memAt_write_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 24 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc192`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem fr_memAt_write_e192 (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
--       (hk : k + 8 ≤ g.N) (f : Nat → BitVec 128)
--       (hf : ∀ i, i < 8 → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
--       MemAt g m0 (writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f 8) (k + 8)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc192.LG`, `AesGcmAllKenc192.Layout`, `AesGcmAllKenc192.MemAt`, `AesGcmAllKenc192.writeBlocks` and `AesGcmAllKenc192.LG.y` (definitions bundle `Kd192B000` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc192.run_mid_e192` of this split imports it.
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
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem fr_memAt_write_e192 (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
    (hk : k + 8 ≤ g.N) (f : Nat → BitVec 128)
    (hf : ∀ i, i < 8 → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
    MemAt g m0 (writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f 8) (k + 8) := by
  sorry

end

end AesGcmAllKenc192
end
