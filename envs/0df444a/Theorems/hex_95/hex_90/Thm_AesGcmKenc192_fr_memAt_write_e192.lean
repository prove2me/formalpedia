-- Prove2me | Theorems.hex_95.hex_90.Thm_AesGcmKenc192_fr_memAt_write_e192
-- name    : AesGcmKenc192.fr_memAt_write_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:23.275379+00:00
-- url     : https://prove2.me/theorems/95909c5b-b88f-5577-9155-ab7edea86e3a
-- title:
--   AesGcmKenc192.fr_memAt_write_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem fr_memAt_write_e192 (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
--       (hk : k + 8 ≤ g.N) (f : Nat → BitVec 128)
--       (hf : ∀ i, i < 8 → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
--       MemAt g m0 (writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f 8) (k + 8)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.LG`, `AesGcmKenc192.Layout`, `AesGcmKenc192.MemAt` and `AesGcmKenc192.LG.y` (definitions bundle `Ke192B000` of this split); `AesGcmKenc192.writeBlocks` (definitions bundle `Ke192B002` of this split).
--
--   **Used by.** The proof of `AesGcmKenc192.front_run_e192` of this split imports it.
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
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ef.hex_ff.Def_Ke192B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem fr_memAt_write_e192 (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
    (hk : k + 8 ≤ g.N) (f : Nat → BitVec 128)
    (hf : ∀ i, i < 8 → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
    MemAt g m0 (writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f 8) (k + 8) := by
  sorry

end

end AesGcmKenc192
end
