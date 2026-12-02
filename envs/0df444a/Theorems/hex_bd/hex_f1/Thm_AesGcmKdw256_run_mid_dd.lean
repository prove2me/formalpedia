-- Prove2me | Theorems.hex_bd.hex_f1.Thm_AesGcmKdw256_run_mid_dd
-- name    : AesGcmKdw256.run_mid_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:37:03.067924+00:00
-- url     : https://prove2.me/theorems/bdf12b1e-2582-5ccf-b896-29b0fa067fb9
-- title:
--   AesGcmKdw256.run_mid_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw`):
--
--   ```lean
--   theorem run_mid_dd {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (g : LG) (L : Layout g m0)
--       {ivP : BitVec 64} (M : MEnv g m0 ivP)
--       (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false)
--       (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
--       (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
--       (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
--       (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
--       (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
--       (h16 : s.regs.regs 16#5 = ivP)
--       (hcpu : CpuHas kdBits cpu := by assumption) :
--       Reach cpu (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
--         AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.Readable`, `AesGcmAllFw.kdBits`, `AesGcmKdw256.AtEnd`, `AesGcmKdw256.LG`, `AesGcmKdw256.Layout`, `AesGcmKdw256.MEnv` and `AesGcmKdw256.fnOff` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.main_nonempty_dd` of this split imports it.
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

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

section
variable {pl : Placement} {ex : String → Option (State → State)} {m0 : Memory}

theorem run_mid_dd {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (g : LG) (L : Layout g m0)
    {ivP : BitVec 64} (M : MEnv g m0 ivP)
    (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
    (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
    (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s.regs.regs 16#5 = ivP)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
      AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u) := by
  sorry

end

end AesGcmKdw256
end
