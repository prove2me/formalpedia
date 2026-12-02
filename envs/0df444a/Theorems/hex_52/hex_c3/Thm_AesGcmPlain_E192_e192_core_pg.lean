-- Prove2me | Theorems.hex_52.hex_c3.Thm_AesGcmPlain_E192_e192_core_pg
-- name    : AesGcmPlain.E192.e192_core_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:47:26.838837+00:00
-- url     : https://prove2.me/theorems/52c3ca30-5bce-5623-8d44-2a7b01864a71
-- title:
--   AesGcmPlain.E192.e192_core_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem e192_core_pg {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) {g : LG} {t : State}
--       (L : Layout g t.mem) (hkl : g.key.length = 24) (hN : 1 ≤ g.N)
--       (houtR : Rd t.mem g.out (16 * g.N))
--       (hpc : t.pc = pl.base + BitVec.ofNat 64 (20624 + 44)) (hrun : t.status = .Running)
--       (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = g.sp0)
--       (h0 : t.regs.regs 0#5 = g.inp) (h1 : t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h2 : t.regs.regs 2#5 = g.out) (h3 : t.regs.regs 3#5 = g.xiP)
--       (h8 : t.regs.regs 8#5 = g.keyP) (h16 : t.regs.regs 16#5 = g.ivP)
--       (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) t (AtEnd pl ex g t.mem 23292 true t.regs.regs)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.AtEnd`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.Rd` and `AesGcmPlain.kbits` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

theorem e192_core_pg {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {g : LG} {t : State}
    (L : Layout g t.mem) (hkl : g.key.length = 24) (hN : 1 ≤ g.N)
    (houtR : Rd t.mem g.out (16 * g.N))
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (20624 + 44)) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = g.sp0)
    (h0 : t.regs.regs 0#5 = g.inp) (h1 : t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : t.regs.regs 2#5 = g.out) (h3 : t.regs.regs 3#5 = g.xiP)
    (h8 : t.regs.regs 8#5 = g.keyP) (h16 : t.regs.regs 16#5 = g.ivP)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) t (AtEnd pl ex g t.mem 23292 true t.regs.regs) := by
  sorry

end AesGcmPlain.E192
end
