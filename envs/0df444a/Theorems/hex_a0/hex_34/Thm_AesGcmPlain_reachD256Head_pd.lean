-- Prove2me | Theorems.hex_a0.hex_34.Thm_AesGcmPlain_reachD256Head_pd
-- name    : AesGcmPlain.reachD256Head_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:02:39.999299+00:00
-- url     : https://prove2.me/theorems/a0340280-6a67-5b02-83e7-f8fcb6c7e040
-- title:
--   AesGcmPlain.reachD256Head_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem reachD256Head_pd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 29020) (hal : s.spAligned = true)
--       (hX : Rd s.mem (baseVal s (some 16#5)) 16)
--       (hK : Rd s.mem (baseVal s (some 8#5)) 240)
--       (hT : Rd s.mem (baseVal s (some 3#5)) 16)
--       (hU : Rd s.mem (baseVal s (some 3#5) + BitVec.ofNat 64 32) 96)
--       (h : (runI iD256Head s).status = .Running →
--         (runI iD256Head s).pc = pl.base + BitVec.ofNat 64 29692 →
--         (P pl ex).CodeLoaded (runI iD256Head s).mem → (runI iD256Head s).sp = s.sp →
--         Mono s.mem (runI iD256Head s).mem → Reach cpu (P pl ex) (runI iD256Head s) Q)
--       (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.Mono`, `AesGcmPlain.Rd`, `AesGcmPlain.baseVal`, `AesGcmPlain.iD256Head`, `AesGcmPlain.kbits` and `AesGcmPlain.runI` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D256.d256_core_pd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reachD256Head_pd {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 29020) (hal : s.spAligned = true)
    (hX : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hT : Rd s.mem (baseVal s (some 3#5)) 16)
    (hU : Rd s.mem (baseVal s (some 3#5) + BitVec.ofNat 64 32) 96)
    (h : (runI iD256Head s).status = .Running →
      (runI iD256Head s).pc = pl.base + BitVec.ofNat 64 29692 →
      (P pl ex).CodeLoaded (runI iD256Head s).mem → (runI iD256Head s).sp = s.sp →
      Mono s.mem (runI iD256Head s).mem → Reach cpu (P pl ex) (runI iD256Head s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  sorry

end AesGcmPlain
end
