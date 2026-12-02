-- Prove2me | Theorems.hex_7f.hex_c9.Thm_AesGcmPlain_end_mem_pg
-- name    : AesGcmPlain.end_mem_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:42.628504+00:00
-- url     : https://prove2.me/theorems/7fc91768-fc17-5621-acbd-9a38af2c7ec9
-- title:
--   AesGcmPlain.end_mem_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D`):
--
--   ```lean
--   theorem end_mem_pg (L : Layout g m0) {m : Memory} (M : MemAt g m0 m (g.N - 1)) (hN : 1 ≤ g.N)
--       (enc : Bool) (v X : BitVec 128) (w : BitVec 64)
--       (hv : leBytes 16 v = (g.y.drop (16 * (g.N - 1))).take 16)
--       (hw : w.truncate 32 = AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) +
--         BitVec.ofNat 32 g.N))
--       (hX : leBytes 16 X = bytesOfBlock (g.acc enc g.N))
--       (m' : Memory) (hm' : m' = Memory.write128 (Memory.writeSized (Memory.write128 m
--         (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) v) .W32 (g.ivP + 0x000000000000000c#64) w) g.xiP X) :
--       (∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
--         (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) →
--         m'.cells a = m0.cells a) ∧
--       (∀ a, m'.perm a = m0.perm a) ∧ WOk m0 m' ∧ Readable m' g.out g.y ∧
--       Readable m' g.xiP (bytesOfBlock (g.acc enc g.N)) ∧
--       Readable m' g.ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.Readable`, `AesGcmKdec.bswap32`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.WOk`, `AesGcmPlain.LG.acc` and `AesGcmPlain.LG.y` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E192.tail_run_pg` and `AesGcmPlain.E256.tail_run_pg` of this split import it.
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
open Arm64 AesGcmAllFw AesGcmGh Sp80038D

section
variable {g : LG} {m0 : Memory}

theorem end_mem_pg (L : Layout g m0) {m : Memory} (M : MemAt g m0 m (g.N - 1)) (hN : 1 ≤ g.N)
    (enc : Bool) (v X : BitVec 128) (w : BitVec 64)
    (hv : leBytes 16 v = (g.y.drop (16 * (g.N - 1))).take 16)
    (hw : w.truncate 32 = AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) +
      BitVec.ofNat 32 g.N))
    (hX : leBytes 16 X = bytesOfBlock (g.acc enc g.N))
    (m' : Memory) (hm' : m' = Memory.write128 (Memory.writeSized (Memory.write128 m
      (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) v) .W32 (g.ivP + 0x000000000000000c#64) w) g.xiP X) :
    (∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
      (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) →
      m'.cells a = m0.cells a) ∧
    (∀ a, m'.perm a = m0.perm a) ∧ WOk m0 m' ∧ Readable m' g.out g.y ∧
    Readable m' g.xiP (bytesOfBlock (g.acc enc g.N)) ∧
    Readable m' g.ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb))) := by
  sorry

end

end AesGcmPlain
end
