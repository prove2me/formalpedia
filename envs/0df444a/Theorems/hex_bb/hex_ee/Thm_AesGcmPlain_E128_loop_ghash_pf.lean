-- Prove2me | Theorems.hex_bb.hex_ee.Thm_AesGcmPlain_E128_loop_ghash_pf
-- name    : AesGcmPlain.E128.loop_ghash_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:09:23.394788+00:00
-- url     : https://prove2.me/theorems/bbee54d2-1ee7-5af5-91ba-93503f467d46
-- title:
--   AesGcmPlain.E128.loop_ghash_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E128`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`, `open E128L1Seg E128L2Seg in`):
--
--   ```lean
--   theorem loop_ghash_pf (H : BitVec 128) (s : State) (pc : BitVec 64) (hH : HRegs H s.vregs.regs) :
--       (runI iE128L2 (shlS (runI iE128L1 s) pc)).vregs.regs 11#5 =
--         G H (s.vregs.regs 11#5) [blkOf (s.vregs.regs 4#5), blkOf (s.vregs.regs 5#5),
--           blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)]
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmPlain.HRegs`, `AesGcmPlain.blkOf`, `AesGcmPlain.iE128L1`, `AesGcmPlain.iE128L2`, `AesGcmPlain.runI` and `AesGcmPlain.shlS` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E128.mid_run_pf` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_1f.hex_f5.Def_PlnF000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open E128L1Seg E128L2Seg in
theorem loop_ghash_pf (H : BitVec 128) (s : State) (pc : BitVec 64) (hH : HRegs H s.vregs.regs) :
    (runI iE128L2 (shlS (runI iE128L1 s) pc)).vregs.regs 11#5 =
      G H (s.vregs.regs 11#5) [blkOf (s.vregs.regs 4#5), blkOf (s.vregs.regs 5#5),
        blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)] := by
  sorry

end AesGcmPlain.E128
end
