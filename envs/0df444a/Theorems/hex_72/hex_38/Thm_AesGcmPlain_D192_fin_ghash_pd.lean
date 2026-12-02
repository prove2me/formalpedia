-- Prove2me | Theorems.hex_72.hex_38.Thm_AesGcmPlain_D192_fin_ghash_pd
-- name    : AesGcmPlain.D192.fin_ghash_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:18.440854+00:00
-- url     : https://prove2.me/theorems/72385929-6f6e-5fdd-8163-0ca8f308b4d1
-- title:
--   AesGcmPlain.D192.fin_ghash_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem fin_ghash_pd (H L M Hh w : BitVec 128) (s : State) (pc : BitVec 64)
--       (h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64)
--       (hH : HRegs H s.vregs.regs) (h8 : s.vregs.regs 8#5 = swap64 w)
--       (h9 : s.vregs.regs 9#5 = L) (h10 : s.vregs.regs 10#5 = M) (h11 : s.vregs.regs 11#5 = Hh) :
--       let u := runI iD192F2 (shlS (runI iD192F1 s) pc)
--       let c := blkOf (s.vregs.regs 5#5) ^^^ w
--       u.vregs.regs 11#5 = AesGcmAllFw.rev64 (swap64 (red8 (L ^^^ pm (lo c) (lo (tw H 1)))
--         (Hh ^^^ pm (hi c) (hi (tw H 1))) (M ^^^ pm (lo c ^^^ hi c) (lo (tw H 1) ^^^ hi (tw H 1)))))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.hi`, `AesGcmAllFw.lo`, `AesGcmAllFw.pm`, `AesGcmAllFw.rev64`, `AesGcmKdec.red8`, `AesGcmKdec.swap64`, `AesGcmPlain.HRegs`, `AesGcmPlain.blkOf`, `AesGcmPlain.iD192F1`, `AesGcmPlain.iD192F2`, `AesGcmPlain.runI`, `AesGcmPlain.shlS` and `AesGcmPlain.D192.tw` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D192.fin_step_pd` of this split imports it.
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

namespace AesGcmPlain.D192

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

theorem fin_ghash_pd (H L M Hh w : BitVec 128) (s : State) (pc : BitVec 64)
    (h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64)
    (hH : HRegs H s.vregs.regs) (h8 : s.vregs.regs 8#5 = swap64 w)
    (h9 : s.vregs.regs 9#5 = L) (h10 : s.vregs.regs 10#5 = M) (h11 : s.vregs.regs 11#5 = Hh) :
    let u := runI iD192F2 (shlS (runI iD192F1 s) pc)
    let c := blkOf (s.vregs.regs 5#5) ^^^ w
    u.vregs.regs 11#5 = AesGcmAllFw.rev64 (swap64 (red8 (L ^^^ pm (lo c) (lo (tw H 1)))
      (Hh ^^^ pm (hi c) (hi (tw H 1))) (M ^^^ pm (lo c ^^^ hi c) (lo (tw H 1) ^^^ hi (tw H 1))))) := by
  sorry

end AesGcmPlain.D192
end
