-- Prove2me | Theorems.hex_62.hex_5c.Thm_AesGcmKenc256_fin_tag_e256
-- name    : AesGcmKenc256.fin_tag_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:45.871896+00:00
-- url     : https://prove2.me/theorems/625c848e-f3c8-54f8-9f5f-680d6e9f27c1
-- title:
--   AesGcmKenc256.fin_tag_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`, `open AesGcmKenc256.T`):
--
--   ```lean
--   theorem fin_tag_e256 (H Y : BitVec 128) (bb : Nat → BitVec 128) (r : Nat) (hr : 1 ≤ r)
--       (b t0 L M Hh T k12 cc : BitVec 128)
--       (hc : swap64 (AesGcmFw.rev64 b ^^^ t0) = tblk Y bb (r - 1))
--       (hL : L = sL H r (tblk Y bb) (r - 1)) (hH : Hh = sH H r (tblk Y bb) (r - 1))
--       (hM : M = sM H r (tblk Y bb) (r - 1)) (hT : T = twist (hpow H 1))
--       (hk : lo k12 = lo (twist (hpow H 1)) ^^^ hi (twist (hpow H 1))) (hcc : lo cc = AesGcmGh.c64) :
--       leBytes 16 (finRed b t0 L M Hh T k12 cc) = bytesOfBlock (G H Y ((List.range r).map bb))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.hi`, `AesGcmFw.lo`, `AesGcmFw.rev64`, `AesGcmGh.G`, `AesGcmGh.c64`, `AesGcmKenc256.sH`, `AesGcmKenc256.sL`, `AesGcmKenc256.sM`, `AesGcmKenc256.swap64` and `AesGcmKenc256.tblk` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.finRed` (definitions bundle `Ke256B002` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.from_cc7_e256` and `AesGcmKenc256.run_s7_e256` of this split import it.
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
import Definitions.hex_24.hex_2c.Def_Ke256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197
open AesGcmKenc256.T

theorem fin_tag_e256 (H Y : BitVec 128) (bb : Nat → BitVec 128) (r : Nat) (hr : 1 ≤ r)
    (b t0 L M Hh T k12 cc : BitVec 128)
    (hc : swap64 (AesGcmFw.rev64 b ^^^ t0) = tblk Y bb (r - 1))
    (hL : L = sL H r (tblk Y bb) (r - 1)) (hH : Hh = sH H r (tblk Y bb) (r - 1))
    (hM : M = sM H r (tblk Y bb) (r - 1)) (hT : T = twist (hpow H 1))
    (hk : lo k12 = lo (twist (hpow H 1)) ^^^ hi (twist (hpow H 1))) (hcc : lo cc = AesGcmGh.c64) :
    leBytes 16 (finRed b t0 L M Hh T k12 cc) = bytesOfBlock (G H Y ((List.range r).map bb)) := by
  sorry

end AesGcmKenc256
end
