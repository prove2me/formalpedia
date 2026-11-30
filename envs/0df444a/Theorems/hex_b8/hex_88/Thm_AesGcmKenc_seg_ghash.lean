-- Prove2me | Theorems.hex_b8.hex_88.Thm_AesGcmKenc_seg_ghash
-- name    : AesGcmKenc.seg_ghash
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:26.033133+00:00
-- url     : https://prove2.me/theorems/b88826d9-9d8d-4201-870c-dfe7c71a8156
-- title:
--   AesGcmKenc.seg_ghash (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem seg_ghash (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
--       (hk : k ≤ g.N) :
--       red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) = g.acc k
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc.At`, `AesGcmKenc.LG`, `AesGcmKenc.Layout`, `AesGcmKenc.accH`, `AesGcmKenc.accL`, `AesGcmKenc.accM`, `AesGcmKenc.mids`, `AesGcmKenc.pows`, `AesGcmKenc.red8`, `AesGcmKenc.redc` and `AesGcmKenc.LG.acc` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc.loop_run` and `AesGcmKenc.run_mid` of this split import it.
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
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem seg_ghash (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
    (hk : k ≤ g.N) :
    red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) = g.acc k := by
  sorry

end

end AesGcmKenc
end
