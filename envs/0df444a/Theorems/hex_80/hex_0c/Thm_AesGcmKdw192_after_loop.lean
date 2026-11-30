-- Prove2me | Theorems.hex_80.hex_0c.Thm_AesGcmKdw192_after_loop
-- name    : AesGcmKdw192.after_loop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:32:28.21462+00:00
-- url     : https://prove2.me/theorems/800cf6b3-3c43-5b21-8e19-9fe71b4b5876
-- title:
--   AesGcmKdw192.after_loop (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem after_loop (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State}
--       {k : Nat} (I : At pl ex g m0 2308 k s) (hk : k ≤ g.N) :
--       Reach (P pl ex) s (AtTail pl ex g m0 k)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmKdw192.At`, `AesGcmKdw192.AtTail`, `AesGcmKdw192.LG` and `AesGcmKdw192.Layout` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192_loop_to_tail` and `AesGcmKdw192.run_mid` of this split import it.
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

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem after_loop (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 2308 k s) (hk : k ≤ g.N) :
    Reach (P pl ex) s (AtTail pl ex g m0 k) := by
  sorry

end

end AesGcmKdw192
end
