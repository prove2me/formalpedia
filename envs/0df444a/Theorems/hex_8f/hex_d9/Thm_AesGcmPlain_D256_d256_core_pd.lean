-- Prove2me | Theorems.hex_8f.hex_d9.Thm_AesGcmPlain_D256_d256_core_pd
-- name    : AesGcmPlain.D256.d256_core_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:57:35.149361+00:00
-- url     : https://prove2.me/theorems/8fd99916-4ae9-5290-9f7e-06612c3e5a53
-- title:
--   AesGcmPlain.D256.d256_core_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D256`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem d256_core_pd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) {g : LG} {t : State}
--       (L : Layout g t.mem) (hkl : g.key.length = 32) (hN : 1 ≤ g.N)
--       (houtR : Rd t.mem g.out (16 * g.N))
--       (hpc : t.pc = pl.base + BitVec.ofNat 64 (28976 + 44)) (hrun : t.status = .Running)
--       (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = g.sp0)
--       (h0 : t.regs.regs 0#5 = g.inp) (h1 : t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h2 : t.regs.regs 2#5 = g.out) (h3 : t.regs.regs 3#5 = g.xiP)
--       (h8 : t.regs.regs 8#5 = g.keyP) (h16 : t.regs.regs 16#5 = g.ivP)
--       (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) t (AtEnd pl ex g t.mem 31852 false t.regs.regs)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.AtEnd`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.Rd` and `AesGcmPlain.kbits` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel` of this split imports it.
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
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

theorem d256_core_pd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {g : LG} {t : State}
    (L : Layout g t.mem) (hkl : g.key.length = 32) (hN : 1 ≤ g.N)
    (houtR : Rd t.mem g.out (16 * g.N))
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (28976 + 44)) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = g.sp0)
    (h0 : t.regs.regs 0#5 = g.inp) (h1 : t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : t.regs.regs 2#5 = g.out) (h3 : t.regs.regs 3#5 = g.xiP)
    (h8 : t.regs.regs 8#5 = g.keyP) (h16 : t.regs.regs 16#5 = g.ivP)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) t (AtEnd pl ex g t.mem 31852 false t.regs.regs) := by
  sorry

end AesGcmPlain.D256
end
