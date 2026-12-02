-- Prove2me | Theorems.hex_aa.hex_57.Thm_AesGcmAllKenc192_after_loop_e192
-- name    : AesGcmAllKenc192.after_loop_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:25:30.128411+00:00
-- url     : https://prove2.me/theorems/aa57c322-c787-5556-9a0c-1f7f16a4cc94
-- title:
--   AesGcmAllKenc192.after_loop_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 24 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc192`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem after_loop_e192 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {s : State}
--       {k : Nat} (I : At pl ex g m0 2304 k s) (hk : k ≤ g.N)  (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s (AtTail pl ex g m0 k)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllKenc192.At`, `AesGcmAllKenc192.AtTail`, `AesGcmAllKenc192.LG`, `AesGcmAllKenc192.Layout` and `AesGcmAllKenc192.kbits` (definitions bundle `Kd192B000` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc192.loop_to_tail_e192` and `AesGcmAllKenc192.run_mid_e192` of this split import it.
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

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem after_loop_e192 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 2304 k s) (hk : k ≤ g.N)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtTail pl ex g m0 k) := by
  sorry

end

end AesGcmAllKenc192
end
