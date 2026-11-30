-- Prove2me | Theorems.hex_87.hex_05.Thm_AesGcmKenc256_chainTailT_e256
-- name    : AesGcmKenc256.chainTailT_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:39:49.410073+00:00
-- url     : https://prove2.me/theorems/870517a8-13cf-49e4-882c-5324a43db53b
-- title:
--   AesGcmKenc256.chainTailT_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem chainTailT_e256 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
--       (hH : RdT s.mem (baseVal s (some 3#5)))
--       (hK : Rd s.mem (baseVal s (some 8#5)) 240)
--       (hM : Rd s.mem (baseVal s (some 10#5)) 8)
--       (h : ∀ d : BitVec 5 → Nat, Rel [3#5, 8#5, 10#5] s d (runI iTail s) → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iTail s)) :
--       chain Q iTail s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.Rd`, `AesGcmKenc256.RdT`, `AesGcmKenc256.Rel`, `AesGcmKenc256.baseVal`, `AesGcmKenc256.iTail` and `AesGcmKenc256.runI` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.chain` (definitions bundle `Ke256B002` of this split).
--
--   **Used by.** The proof of `AesGcmKenc256.after_loop_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_24.hex_2c.Def_Ke256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem chainTailT_e256 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5, 8#5, 10#5] s d (runI iTail s) → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iTail s)) :
    chain Q iTail s := by
  sorry

end AesGcmKenc256
end
