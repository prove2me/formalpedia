-- Prove2me | Theorems.hex_ca.hex_2d.Thm_AesGcmPlain_ext8_self_pg
-- name    : AesGcmPlain.ext8_self_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:42.77883+00:00
-- url     : https://prove2.me/theorems/ca2da672-bc2b-5f20-99d7-81ec5d50e0ce
-- title:
--   AesGcmPlain.ext8_self_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open Arm64 AesGcmAllFw AesGcmKdec`):
--
--   ```lean
--   theorem ext8_self_pg (t : BitVec 128) : ext8 t t = swap64 t
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdec.swap64` and `AesGcmPlain.ext8` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E192.e192_core_pg`, `AesGcmPlain.E192.loop_ghash_pg`, `AesGcmPlain.E192.mid_run_pg`, `AesGcmPlain.E192.tail_run_pg`, `AesGcmPlain.E192.tail_start_pg`, `AesGcmPlain.E256.e256_core_pg`, `AesGcmPlain.E256.loop_step_pg`, `AesGcmPlain.E256.mid_run_pg`, `AesGcmPlain.E256.tail_run_pg` and `AesGcmPlain.E256.tail_start_pg` of this split import it.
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
set_option linter.unusedSimpArgs false

namespace AesGcmPlain

open Arm64 AesGcmAllFw AesGcmKdec

theorem ext8_self_pg (t : BitVec 128) : ext8 t t = swap64 t := by
  sorry

end AesGcmPlain
end
