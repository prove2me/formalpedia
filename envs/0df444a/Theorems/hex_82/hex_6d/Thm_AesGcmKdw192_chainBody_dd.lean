-- Prove2me | Theorems.hex_82.hex_6d.Thm_AesGcmKdw192_chainBody_dd
-- name    : AesGcmKdw192.chainBody_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:23:34.96716+00:00
-- url     : https://prove2.me/theorems/826de7e2-70f4-5a83-b318-cc87543da896
-- title:
--   AesGcmKdw192.chainBody_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw`):
--
--   ```lean
--   theorem chainBody_dd (s : State) (Q : State → Prop) (hal : s.spAligned = true)
--       (hI : Rd s.mem (baseVal s (some 0#5)) 128)
--       (hO : Wr s.mem (baseVal s (some 2#5)) 128)
--       (hH : RdT s.mem (baseVal s (some 3#5)))
--       (hK : Rd s.mem (baseVal s (some 8#5)) 208)
--       (hM : Rd s.mem (baseVal s (some 10#5)) 8)
--       (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iBody s)) :
--       chain Q iBody s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.Rd`, `AesGcmKdw.RdT`, `AesGcmKdw.Rel`, `AesGcmKdw.Wr`, `AesGcmKdw.baseVal`, `AesGcmKdw.chain`, `AesGcmKdw.runI` and `AesGcmKdw192.iBody` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw192.loop_to_tail_dd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw

theorem chainBody_dd (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 208)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iBody s)) :
    chain Q iBody s := by
  sorry

end AesGcmKdw192
end
