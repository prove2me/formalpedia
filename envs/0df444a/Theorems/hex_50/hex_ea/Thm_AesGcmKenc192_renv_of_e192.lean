-- Prove2me | Theorems.hex_50.hex_ea.Thm_AesGcmKenc192_renv_of_e192
-- name    : AesGcmKenc192.renv_of_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:16.759591+00:00
-- url     : https://prove2.me/theorems/50ea22aa-3cd4-50d1-aa5e-76afda312a68
-- title:
--   AesGcmKenc192.renv_of_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem renv_of_e192 {ivP : BitVec 64} (L : Layout g m0) (hN : 1 ≤ g.N) (s : State) (hsp : s.sp = g.sp0)
--       (hcP : g.cP = g.sp0 + 64#64)
--       (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h3 : s.regs.regs 3#5 = g.xiP) (h8 : s.regs.regs 8#5 = g.keyP)
--       (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N)) (h16 : s.regs.regs 16#5 = ivP)
--       (R : BitVec 5 → BitVec 64) (hR : ∀ r, r ≠ 0#5 → r ≠ 2#5 → R r = (runI iHead s).regs.regs r) :
--       REnv { g with r0 := R } ivP s.regs.regs
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc192.LG`, `AesGcmKenc192.Layout`, `AesGcmKenc192.REnv` and `AesGcmKenc192.runI` (definitions bundle `Ke192B000` of this split); `AesGcmKenc192.iHead` (definitions bundle `Ke192B001` of this split).
--
--   **Used by.** The proof of `AesGcmKenc192.front_run_e192` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000
import Definitions.hex_fb.hex_ba.Def_Ke192B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem renv_of_e192 {ivP : BitVec 64} (L : Layout g m0) (hN : 1 ≤ g.N) (s : State) (hsp : s.sp = g.sp0)
    (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h3 : s.regs.regs 3#5 = g.xiP) (h8 : s.regs.regs 8#5 = g.keyP)
    (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N)) (h16 : s.regs.regs 16#5 = ivP)
    (R : BitVec 5 → BitVec 64) (hR : ∀ r, r ≠ 0#5 → r ≠ 2#5 → R r = (runI iHead s).regs.regs r) :
    REnv { g with r0 := R } ivP s.regs.regs := by
  sorry

end

end AesGcmKenc192
end
