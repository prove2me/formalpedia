-- Prove2me | Theorems.hex_7d.hex_c0.Thm_AesGcmPlain_acc_step_pg
-- name    : AesGcmPlain.acc_step_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:18.925939+00:00
-- url     : https://prove2.me/theorems/7dc0c91a-0dbe-5e71-a895-9175307b9d52
-- title:
--   AesGcmPlain.acc_step_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem acc_step_pg (L : Layout g m0) (enc : Bool) (j r : Nat) (hj : j + r ≤ g.N)
--       (f : Nat → BitVec 128)
--       (hf : ∀ i, i < r → f i = blockOfBytes (((g.hx enc).drop (16 * (j + i))).take 16)) :
--       G g.H (g.acc enc j) ((List.range r).map f) = g.acc enc (j + r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.LG.acc` and `AesGcmPlain.LG.hx` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E192.acc_four_pg`, `AesGcmPlain.E192.loop_run_pg`, `AesGcmPlain.E192.tail_run_pg`, `AesGcmPlain.E256.loop_step_pg`, `AesGcmPlain.E256.mid_run_pg` and `AesGcmPlain.E256.tail_run_pg` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem acc_step_pg (L : Layout g m0) (enc : Bool) (j r : Nat) (hj : j + r ≤ g.N)
    (f : Nat → BitVec 128)
    (hf : ∀ i, i < r → f i = blockOfBytes (((g.hx enc).drop (16 * (j + i))).take 16)) :
    G g.H (g.acc enc j) ((List.range r).map f) = g.acc enc (j + r) := by
  sorry

end

end AesGcmPlain
end
