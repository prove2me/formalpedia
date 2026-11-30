-- Prove2me | Theorems.hex_ce.hex_03.Thm_AesGcmKenc256_main_nonempty_e256
-- name    : AesGcmKenc256.main_nonempty_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:56.348874+00:00
-- url     : https://prove2.me/theorems/ce036b8c-971c-5b59-a650-7bdbbad3e158
-- title:
--   AesGcmKenc256.main_nonempty_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D`):
--
--   ```lean
--   theorem main_nonempty_e256 (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
--       (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
--       (hpc : s0.pc = pl.base + BitVec.ofNat 64 48352) (hrun : s0.status = .Running)
--       (hpre : s0.mem ⊨ (kernelSpecNoWrap 32 true).pre gh s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)
--       (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
--       Reach (P pl ex) s0 (Done pl (kernelSpecNoWrap 32 true) gh R s0)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.Done`, `AesGcmFw.P` and `AesGcmFw.Reach` (definitions bundle `Ke256B000` of this split).
--
--   **Used by.** The proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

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
import Definitions.hex_b6.hex_88.Def_Ke256B000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D

set_option maxHeartbeats 1000000 in
theorem main_nonempty_e256 (pl : Placement) (ex : String → Option (State → State)) (hEnv : EnvOk pl ex)
    (gh : BulkGhost) (R : SepProp) (s0 : State) (hne : gh.input ≠ [])
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 48352) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ (kernelSpecNoWrap 32 true).pre gh s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach (P pl ex) s0 (Done pl (kernelSpecNoWrap 32 true) gh R s0) := by
  sorry

end AesGcmKenc256
end
