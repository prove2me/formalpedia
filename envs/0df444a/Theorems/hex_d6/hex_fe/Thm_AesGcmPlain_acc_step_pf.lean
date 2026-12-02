-- Prove2me | Theorems.hex_d6.hex_fe.Thm_AesGcmPlain_acc_step_pf
-- name    : AesGcmPlain.acc_step_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:12:09.849219+00:00
-- url     : https://prove2.me/theorems/d6feaac1-a701-57d2-b121-0a5040c21949
-- title:
--   AesGcmPlain.acc_step_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem acc_step_pf (L : Layout g m0) (enc : Bool) (j r : Nat) (hj : j + r ≤ g.N)
--       (f : Nat → BitVec 128)
--       (hf : ∀ i, i < r → f i = blockOfBytes (((g.hx enc).drop (16 * (j + i))).take 16)) :
--       G g.H (g.acc enc j) ((List.range r).map f) = g.acc enc (j + r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.LG.acc` and `AesGcmPlain.LG.hx` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E128.lb_step_pf`, `AesGcmPlain.E128.mid_run_pf` and `AesGcmPlain.E128.tail_run_pf` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem acc_step_pf (L : Layout g m0) (enc : Bool) (j r : Nat) (hj : j + r ≤ g.N)
    (f : Nat → BitVec 128)
    (hf : ∀ i, i < r → f i = blockOfBytes (((g.hx enc).drop (16 * (j + i))).take 16)) :
    G g.H (g.acc enc j) ((List.range r).map f) = g.acc enc (j + r) := by
  sorry

end

end AesGcmPlain
end
