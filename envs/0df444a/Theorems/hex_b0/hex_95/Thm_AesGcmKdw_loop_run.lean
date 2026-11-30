-- Prove2me | Theorems.hex_b0.hex_95.Thm_AesGcmKdw_loop_run
-- name    : AesGcmKdw.loop_run
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:22:01.955701+00:00
-- url     : https://prove2.me/theorems/b095b731-23d8-527d-8634-130c606ca342
-- title:
--   AesGcmKdw.loop_run (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem loop_run (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State} {k : Nat}
--       (I : At pl ex g m0 912 k s) (h8 : 8 ∣ k) (hk : k < 8 * g.B) :
--       Reach (P pl ex) s (At pl ex g m0 2040 (8 * g.B))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmKdw.At`, `AesGcmKdw.LG`, `AesGcmKdw.Layout` and `AesGcmKdw.LG.B` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw_loop_to_tail` and `AesGcmKdw.run_mid` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem loop_run (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State} {k : Nat}
    (I : At pl ex g m0 912 k s) (h8 : 8 ∣ k) (hk : k < 8 * g.B) :
    Reach (P pl ex) s (At pl ex g m0 2040 (8 * g.B)) := by
  sorry

end

end AesGcmKdw
end
