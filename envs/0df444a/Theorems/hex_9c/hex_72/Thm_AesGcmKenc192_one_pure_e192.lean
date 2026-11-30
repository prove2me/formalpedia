-- Prove2me | Theorems.hex_9c.hex_72.Thm_AesGcmKenc192_one_pure_e192
-- name    : AesGcmKenc192.one_pure_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:36:06.139379+00:00
-- url     : https://prove2.me/theorems/9c72f788-cdd3-5843-ad62-12d50b228e9e
-- title:
--   AesGcmKenc192.one_pure_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem one_pure_e192 {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
--       (hok : ∀ s : State, Ok i s)
--       (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
--       (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d []
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.Acc`, `AesGcmKenc192.Ok`, `AesGcmKenc192.One` and `AesGcmKenc192.eff` (definitions bundle `Ke192B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc192.chainBodyT_e192`, `AesGcmKenc192.chainTailT_e192`, `AesGcmKenc192.from_cc2_e192`, `AesGcmKenc192.from_cc4_e192`, `AesGcmKenc192.from_cc7_e192`, `AesGcmKenc192.front_run_e192`, `AesGcmKenc192.reachHead_e192`, `AesGcmKenc192.run_s7_e192` and `AesGcmKenc192.tail_run_fix_e192` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000

section

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem one_pure_e192 {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  sorry

end AesGcmKenc192
end
