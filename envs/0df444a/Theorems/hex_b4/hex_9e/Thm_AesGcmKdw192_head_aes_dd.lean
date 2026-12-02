-- Prove2me | Theorems.hex_b4.hex_9e.Thm_AesGcmKdw192_head_aes_dd
-- name    : AesGcmKdw192.head_aes_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:24:15.549806+00:00
-- url     : https://prove2.me/theorems/b49e5ac6-b5a3-55b2-8452-88ec9344a14a
-- title:
--   AesGcmKdw192.head_aes_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw`, `open _root_.AesGcmKdw192.HeadSeg in`):
--
--   ```lean
--   theorem head_aes_dd (s : State) :
--       let s' := runI iHead s
--       s'.vregs.regs 0#5 = aese (rk s 11) (wst (rk s) (hcb s 0) 11) ∧
--       s'.vregs.regs 1#5 = aese (rk s 11) (wst (rk s) (hcb s 1) 11) ∧
--       s'.vregs.regs 2#5 = aese (rk s 11) (wst (rk s) (hcb s 2) 11) ∧
--       s'.vregs.regs 3#5 = aese (rk s 11) (wst (rk s) (hcb s 3) 11) ∧
--       s'.vregs.regs 4#5 = aese (rk s 11) (wst (rk s) (hcb s 4) 11) ∧
--       s'.vregs.regs 5#5 = aese (rk s 11) (wst (rk s) (hcb s 5) 11) ∧
--       s'.vregs.regs 6#5 = aese (rk s 11) (wst (rk s) (hcb s 6) 11) ∧
--       s'.vregs.regs 7#5 = aese (rk s 11) (wst (rk s) (hcb s 7) 11)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.aese`, `AesGcmKdw.runI`, `AesGcmKdw192.hcb`, `AesGcmKdw192.iHead`, `AesGcmKdw192.rk` and `AesGcmKdw192.wst` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw192.front_run_dd` of this split imports it.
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
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open _root_.AesGcmKdw192.HeadSeg in
theorem head_aes_dd (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 0#5 = aese (rk s 11) (wst (rk s) (hcb s 0) 11) ∧
    s'.vregs.regs 1#5 = aese (rk s 11) (wst (rk s) (hcb s 1) 11) ∧
    s'.vregs.regs 2#5 = aese (rk s 11) (wst (rk s) (hcb s 2) 11) ∧
    s'.vregs.regs 3#5 = aese (rk s 11) (wst (rk s) (hcb s 3) 11) ∧
    s'.vregs.regs 4#5 = aese (rk s 11) (wst (rk s) (hcb s 4) 11) ∧
    s'.vregs.regs 5#5 = aese (rk s 11) (wst (rk s) (hcb s 5) 11) ∧
    s'.vregs.regs 6#5 = aese (rk s 11) (wst (rk s) (hcb s 6) 11) ∧
    s'.vregs.regs 7#5 = aese (rk s 11) (wst (rk s) (hcb s 7) 11) := by
  sorry

end AesGcmKdw192
end
