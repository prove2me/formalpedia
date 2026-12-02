-- Prove2me | Theorems.hex_c2.hex_1f.Thm_AesGcmPlain_reachE128T3_pf
-- name    : AesGcmPlain.reachE128T3_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:12:10.450531+00:00
-- url     : https://prove2.me/theorems/c21fc858-771d-56e3-86e5-5b41e477b09f
-- title:
--   AesGcmPlain.reachE128T3_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem reachE128T3_pf {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 17656) (hal : s.spAligned = true)
--       (h : (runI iE128T3 s).status = .Running →
--         (runI iE128T3 s).pc = pl.base + BitVec.ofNat 64 17660 →
--         (P pl ex).CodeLoaded (runI iE128T3 s).mem → (runI iE128T3 s).sp = s.sp →
--         Mono s.mem (runI iE128T3 s).mem → Reach cpu (P pl ex) (runI iE128T3 s) Q)
--       (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.Mono`, `AesGcmPlain.iE128T3`, `AesGcmPlain.kbits` and `AesGcmPlain.runI` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E128.tail_start_pf` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reachE128T3_pf {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17656) (hal : s.spAligned = true)
    (h : (runI iE128T3 s).status = .Running →
      (runI iE128T3 s).pc = pl.base + BitVec.ofNat 64 17660 →
      (P pl ex).CodeLoaded (runI iE128T3 s).mem → (runI iE128T3 s).sp = s.sp →
      Mono s.mem (runI iE128T3 s).mem → Reach cpu (P pl ex) (runI iE128T3 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  sorry

end AesGcmPlain
end
