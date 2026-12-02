-- Prove2me | Theorems.hex_6e.hex_4b.Thm_AesGcmAllKenc256_one_pure_e256
-- name    : AesGcmAllKenc256.one_pure_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:43.471685+00:00
-- url     : https://prove2.me/theorems/6e4b55f7-d6be-5b4c-89e0-90a494a4f21d
-- title:
--   AesGcmAllKenc256.one_pure_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem one_pure_e256 {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
--       (hok : ∀ s : State, Ok i s)
--       (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
--       (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d []
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.Acc`, `AesGcmAllKenc256.Ok` and `AesGcmAllKenc256.eff` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.One` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proofs of `AesGcmAllKenc256.casc1_step_e256`, `AesGcmAllKenc256.casc3_step_e256`, `AesGcmAllKenc256.casc5_step_e256`, `AesGcmAllKenc256.casc7_step_e256`, `AesGcmAllKenc256.chainBodyT_e256`, `AesGcmAllKenc256.chainHead_e256`, `AesGcmAllKenc256.chainTailT_e256`, `AesGcmAllKenc256.from_cc1_e256`, `AesGcmAllKenc256.from_cc2_e256`, `AesGcmAllKenc256.from_cc3_e256`, `AesGcmAllKenc256.from_cc4_e256`, `AesGcmAllKenc256.from_cc5_e256`, `AesGcmAllKenc256.from_cc6_e256`, `AesGcmAllKenc256.from_cc7_e256`, `AesGcmAllKenc256.front_run_e256`, `AesGcmAllKenc256.run_s1_e256`, `AesGcmAllKenc256.run_s3_e256`, `AesGcmAllKenc256.run_s5_e256`, `AesGcmAllKenc256.run_s7_e256` and `AesGcmAllKenc256.tail_run_fix_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem one_pure_e256 {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  sorry

end AesGcmAllKenc256
end
