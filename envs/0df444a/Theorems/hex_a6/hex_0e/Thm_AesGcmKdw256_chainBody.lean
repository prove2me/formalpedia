-- Prove2me | Theorems.hex_a6.hex_0e.Thm_AesGcmKdw256_chainBody
-- name    : AesGcmKdw256.chainBody
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:46:10.825067+00:00
-- url     : https://prove2.me/theorems/a60e01eb-e2dd-5ac2-92f8-c31053c34cf2
-- title:
--   AesGcmKdw256.chainBody (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw`):
--
--   ```lean
--   theorem chainBody (s : State) (Q : State → Prop) (hal : s.spAligned = true)
--       (hI : Rd s.mem (baseVal s (some 0#5)) 128)
--       (hO : Wr s.mem (baseVal s (some 2#5)) 128)
--       (hH : RdT s.mem (baseVal s (some 3#5)))
--       (hK : Rd s.mem (baseVal s (some 8#5)) 240)
--       (hM : Rd s.mem (baseVal s (some 10#5)) 8)
--       (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iBody s)) :
--       chain Q iBody s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.Rd`, `AesGcmKdw.RdT`, `AesGcmKdw.Rel`, `AesGcmKdw.Wr`, `AesGcmKdw.baseVal`, `AesGcmKdw.chain` and `AesGcmKdw.runI` (definitions bundle `KdwB000` of this split); `AesGcmKdw256.iBody` (definitions bundle `KdwB001` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256_loop_run` and `AesGcmKdw256.run_mid` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Definitions.hex_c5.hex_9c.Def_KdwB001

section

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem chainBody (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5, 8#5, 10#5] s d (runI iBody s) → d 0#5 = 128 → d 2#5 = 128 → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iBody s)) :
    chain Q iBody s := by
  sorry

end AesGcmKdw256
end
