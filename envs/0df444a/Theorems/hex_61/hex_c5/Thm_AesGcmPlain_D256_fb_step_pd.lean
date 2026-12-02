-- Prove2me | Theorems.hex_61.hex_c5.Thm_AesGcmPlain_D256_fb_step_pd
-- name    : AesGcmPlain.D256.fb_step_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:57:35.660712+00:00
-- url     : https://prove2.me/theorems/61c5166b-c0ce-5340-8ad4-bac3535af4a7
-- title:
--   AesGcmPlain.D256.fb_step_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D256`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain`):
--
--   ```lean
--   theorem fb_step_pd {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
--       (h10 : g.nr = 14) {s : State}
--       (I : HdOut pl ex g m0 { s with pc := pl.base + BitVec.ofNat 64 29692 })
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 29696) (hB : 1 ≤ B4 g)
--       (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s (At pl ex g m0 (if 4 < 4 * B4 g then 29828 else 30656) 4)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.kbits`, `AesGcmPlain.D256.At`, `AesGcmPlain.D256.B4`, `AesGcmPlain.D256.HdOut` and `AesGcmPlain.LG.nr` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D256.mid_run_pd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem fb_step_pd {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (h10 : g.nr = 14) {s : State}
    (I : HdOut pl ex g m0 { s with pc := pl.base + BitVec.ofNat 64 29692 })
    (hpc : s.pc = pl.base + BitVec.ofNat 64 29696) (hB : 1 ≤ B4 g)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (At pl ex g m0 (if 4 < 4 * B4 g then 29828 else 30656) 4) := by
  sorry

end

end AesGcmPlain.D256
end
