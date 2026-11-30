-- Prove2me | Theorems.hex_58.hex_c4.Thm_AesGcmKenc_sim_chain
-- name    : AesGcmKenc.sim_chain
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:38:24.635161+00:00
-- url     : https://prove2.me/theorems/58c4364d-7c2c-5d7e-bc47-7341456a5e52
-- title:
--   AesGcmKenc.sim_chain (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
--       ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
--         Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
--         (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc.Acc`, `AesGcmKenc.Perm0`, `AesGcmKenc.Rel`, `AesGcmKenc.Sim`, `AesGcmKenc.chain` and `AesGcmKenc.runI` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc.chainBodyT`, `AesGcmKenc.chainTailT`, `AesGcmKenc.from_cc3`, `AesGcmKenc.from_cc6`, `AesGcmKenc.from_cc7`, `AesGcmKenc.front_run`, `AesGcmKenc.reachHead`, `AesGcmKenc.run_s6` and `AesGcmKenc.tail_run_fix` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  := by
  sorry

end AesGcmKenc
end
