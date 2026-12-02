-- Prove2me | Theorems.hex_7d.hex_fe.Thm_AesGcmPlain_E256_out_block_pg
-- name    : AesGcmPlain.E256.out_block_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:50:31.054321+00:00
-- url     : https://prove2.me/theorems/7dfef1c9-6c73-5714-920f-54a74169b7c5
-- title:
--   AesGcmPlain.E256.out_block_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E256`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem out_block_pg (L : Layout g m0) (E : REnv g m0 R) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
--       (j : Nat) (hkj : k ≤ j) (hj : j < g.N) (K : Nat → BitVec 128)
--       (hK : ∀ i, i < 14 → K i = rk g m0 i) :
--       leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j)) ^^^ rk g m0 14 ^^^
--           aesPre 14 K (ctrW g.c0 j)) = (g.y.drop (16 * j)).take 16
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.aesPre`, `AesGcmPlain.ctrW`, `AesGcmPlain.E256.REnv`, `AesGcmPlain.E256.rk` and `AesGcmPlain.LG.y` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E256.c1_step_pg`, `AesGcmPlain.E256.c2_step_pg`, `AesGcmPlain.E256.c3_step_pg`, `AesGcmPlain.E256.fb_step_pg`, `AesGcmPlain.E256.loop_step_pg` and `AesGcmPlain.E256.tc_start_pg` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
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
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem out_block_pg (L : Layout g m0) (E : REnv g m0 R) {m : Memory} {k : Nat} (M : MemAt g m0 m k)
    (j : Nat) (hkj : k ≤ j) (hj : j < g.N) (K : Nat → BitVec 128)
    (hK : ∀ i, i < 14 → K i = rk g m0 i) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j)) ^^^ rk g m0 14 ^^^
        aesPre 14 K (ctrW g.c0 j)) = (g.y.drop (16 * j)).take 16 := by
  sorry

end

end AesGcmPlain.E256
end
