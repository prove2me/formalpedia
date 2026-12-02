-- Prove2me | Theorems.hex_67.hex_c8.Thm_AesGcmKdw256_goCasc6_dd
-- name    : AesGcmKdw256.goCasc6_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:14.573501+00:00
-- url     : https://prove2.me/theorems/67c88fd7-2cca-58fd-a05b-7b2e42317113
-- title:
--   AesGcmKdw256.goCasc6_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw`):
--
--   ```lean
--   theorem goCasc6_dd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 57100) (hal : s.spAligned = true)
--       (hH : RdT s.mem (baseVal s (some 3#5)))
--       (h : (runI iCasc6 s).status = .Running →
--         (runI iCasc6 s).pc = pl.base + BitVec.ofNat 64 57112 →
--         (P pl ex).CodeLoaded (runI iCasc6 s).mem → (runI iCasc6 s).sp = s.sp → (runI iCasc6 s).spAligned = true →
--         Mono s.mem (runI iCasc6 s).mem → Reach cpu (P pl ex) (runI iCasc6 s) Q)
--       (hcpu : CpuHas kdBits cpu := by assumption) :
--       Reach cpu (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.kdBits`, `AesGcmKdw.Mono`, `AesGcmKdw.RdT`, `AesGcmKdw.baseVal`, `AesGcmKdw.runI` and `AesGcmKdw256.iCasc6` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.casc6_step_dd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem goCasc6_dd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 57100) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iCasc6 s).status = .Running →
      (runI iCasc6 s).pc = pl.base + BitVec.ofNat 64 57112 →
      (P pl ex).CodeLoaded (runI iCasc6 s).mem → (runI iCasc6 s).sp = s.sp → (runI iCasc6 s).spAligned = true →
      Mono s.mem (runI iCasc6 s).mem → Reach cpu (P pl ex) (runI iCasc6 s) Q)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  sorry

end AesGcmKdw256
end
