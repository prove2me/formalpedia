-- Prove2me | Theorems.hex_73.hex_cc.Thm_AesGcmPlain_D128_loop_ghash_pd
-- name    : AesGcmPlain.D128.loop_ghash_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:49:03.427589+00:00
-- url     : https://prove2.me/theorems/73ccd6a5-382f-5b98-86bc-a4047bfc40ed
-- title:
--   AesGcmPlain.D128.loop_ghash_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D128`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`, `open D128L1Seg D128L2Seg in`):
--
--   ```lean
--   theorem loop_ghash_pd (H : BitVec 128) (s : State) (pc : BitVec 64) (hH : HRegs H s.vregs.regs) :
--       (runI iD128L2 (shlS (runI iD128L1 s) pc)).vregs.regs 11#5 =
--         G H (s.vregs.regs 11#5) [swap64 (s.vregs.regs 4#5), swap64 (s.vregs.regs 5#5),
--           blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)]
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmKdec.swap64`, `AesGcmPlain.HRegs`, `AesGcmPlain.blkOf`, `AesGcmPlain.iD128L1`, `AesGcmPlain.iD128L2`, `AesGcmPlain.runI` and `AesGcmPlain.shlS` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D128.mid_run_pd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open D128L1Seg D128L2Seg in
theorem loop_ghash_pd (H : BitVec 128) (s : State) (pc : BitVec 64) (hH : HRegs H s.vregs.regs) :
    (runI iD128L2 (shlS (runI iD128L1 s) pc)).vregs.regs 11#5 =
      G H (s.vregs.regs 11#5) [swap64 (s.vregs.regs 4#5), swap64 (s.vregs.regs 5#5),
        blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)] := by
  sorry

end AesGcmPlain.D128
end
