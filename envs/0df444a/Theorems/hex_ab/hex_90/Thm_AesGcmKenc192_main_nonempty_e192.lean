-- Prove2me | Theorems.hex_ab.hex_90.Thm_AesGcmKenc192_main_nonempty_e192
-- name    : AesGcmKenc192.main_nonempty_e192
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:38.398834+00:00
-- url     : https://prove2.me/theorems/ab909483-cdeb-5bae-a9df-2f2e2d7ae183
-- title:
--   AesGcmKenc192.main_nonempty_e192 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D`):
--
--   ```lean
--   theorem main_nonempty_e192 (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
--       (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
--       (hpc : s0.pc = pl.base + BitVec.ofNat 64 39728) (hrun : s0.status = .Running)
--       (hpre : s0.mem ⊨ (kernelSpecNoWrap 24 true).pre gh s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)
--       (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
--       Reach (P pl ex) s0 (Done pl (kernelSpecNoWrap 24 true) gh R s0)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.Done`, `AesGcmFw.P` and `AesGcmFw.Reach` (definitions bundle `Ke192B000` of this split).
--
--   **Used by.** The proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D

set_option maxHeartbeats 1000000 in
theorem main_nonempty_e192 (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
    (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 39728) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecNoWrap 24 true).pre gh s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach (P pl ex) s0 (Done pl (kernelSpecNoWrap 24 true) gh R s0) := by
  sorry

end AesGcmKenc192
end
