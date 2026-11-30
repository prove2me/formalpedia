-- Prove2me | Theorems.hex_da.hex_cc.Thm_AesGcmKenc256_one_pure_e256
-- name    : AesGcmKenc256.one_pure_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:51.756774+00:00
-- url     : https://prove2.me/theorems/daccc54f-ab2f-4e59-b309-7c207fa257f1
-- title:
--   AesGcmKenc256.one_pure_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem one_pure_e256 {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
--       (hok : ∀ s : State, Ok i s)
--       (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
--       (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d []
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.Acc`, `AesGcmKenc256.Ok`, `AesGcmKenc256.One` and `AesGcmKenc256.eff` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.chainBodyT_e256`, `AesGcmKenc256.chainHead_e256`, `AesGcmKenc256.chainTailT_e256`, `AesGcmKenc256.from_cc1_e256`, `AesGcmKenc256.from_cc3_e256`, `AesGcmKenc256.from_cc5_e256`, `AesGcmKenc256.from_cc7_e256`, `AesGcmKenc256.run_mid_e256`, `AesGcmKenc256.run_s7_e256` and `AesGcmKenc256.tail_run_fix_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000

section

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem one_pure_e256 {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  sorry

end AesGcmKenc256
end
