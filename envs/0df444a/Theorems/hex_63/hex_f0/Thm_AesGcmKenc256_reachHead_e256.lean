-- Prove2me | Theorems.hex_63.hex_f0.Thm_AesGcmKenc256_reachHead_e256
-- name    : AesGcmKenc256.reachHead_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:35.293587+00:00
-- url     : https://prove2.me/theorems/63f0e302-dd00-5d3b-ba74-5fda375cd45d
-- title:
--   AesGcmKenc256.reachHead_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem reachHead_e256 {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 48396) (hal : s.spAligned = true)
--       (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
--       (hK : Rd s.mem (baseVal s (some 8#5)) 240)
--       (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
--       (h : (runI iHead s).status = .Running →
--         (runI iHead s).pc = pl.base + BitVec.ofNat 64 49412 →
--         (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
--         Mono s.mem (runI iHead s).mem → Reach (P pl ex) (runI iHead s) Q) :
--       Reach (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmKenc256.Mono`, `AesGcmKenc256.Rd`, `AesGcmKenc256.baseVal` and `AesGcmKenc256.runI` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.iHead` (definitions bundle `Ke256B001` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256_front_run_e256` and `AesGcmKenc256.run_mid_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Definitions.hex_55.hex_2d.Def_Ke256B001

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc256
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem reachHead_e256 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48396) (hal : s.spAligned = true)
    (hIv : Rd s.mem (baseVal s (some 16#5)) 16)
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hXi : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iHead s).status = .Running →
      (runI iHead s).pc = pl.base + BitVec.ofNat 64 49412 →
      (P pl ex).CodeLoaded (runI iHead s).mem → (runI iHead s).sp = s.sp →
      Mono s.mem (runI iHead s).mem → Reach (P pl ex) (runI iHead s) Q) :
    Reach (P pl ex) s Q := by
  sorry

end AesGcmKenc256
end
