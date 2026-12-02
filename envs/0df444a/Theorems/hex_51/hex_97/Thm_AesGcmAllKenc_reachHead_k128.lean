-- Prove2me | Theorems.hex_51.hex_97.Thm_AesGcmAllKenc_reachHead_k128
-- name    : AesGcmAllKenc.reachHead_k128
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:16:17.718368+00:00
-- url     : https://prove2.me/theorems/51971739-bad5-5ac0-af0b-bb5b111b1f36
-- title:
--   AesGcmAllKenc.reachHead_k128 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 16 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem reachHead_k128 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 31948) (hal : s.spAligned = true)
--       (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
--       (hK : Rd s.mem (baseVal s (some 8#5)) 176)
--       (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
--       (h : (runI iHead s).status = .Running →
--         (runI iHead s).pc = pl.base + BitVec.ofNat 64 32700 →
--         (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
--         Mono s.mem (runI iHead s).mem → Reach cpu (P pl ex) (runI iHead s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllKenc.Mono`, `AesGcmAllKenc.Rd`, `AesGcmAllKenc.baseVal`, `AesGcmAllKenc.iHead`, `AesGcmAllKenc.kbits` and `AesGcmAllKenc.runI` (definitions bundle `Kd128B000` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc.front_run_k128` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 16 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_41.hex_77.Def_Kd128B000

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reachHead_k128 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 31948) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 176)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iHead s).status = .Running →
      (runI iHead s).pc = pl.base + BitVec.ofNat 64 32700 →
      (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
      Mono s.mem (runI iHead s).mem → Reach cpu (P pl ex) (runI iHead s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  sorry

end AesGcmAllKenc
end
