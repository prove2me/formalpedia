-- Prove2me | Theorems.hex_9e.hex_f0.Thm_AesGcmKdw192_load_ptrs
-- name    : AesGcmKdw192.load_ptrs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:33:37.87342+00:00
-- url     : https://prove2.me/theorems/9ef02c22-6d58-515e-8a8c-c01785284878
-- title:
--   AesGcmKdw192.load_ptrs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw`, `open _root_.AesGcmKdw192.LoadSeg in`):
--
--   ```lean
--   theorem load_ptrs (s : State) :
--       let s' := runI iLoad s
--       s'.regs.regs 0#5 = s.regs.regs 0#5 + 128#64 ∧ s'.regs.regs 2#5 = s.regs.regs 2#5 + 128#64 ∧
--       s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 128#64) (~~~(s.regs.regs 5#5)) true).2
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.runI` and `AesGcmKdw192.iLoad` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192.at_of_load` and `AesGcmKdw192.front_run` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open _root_.AesGcmKdw192.LoadSeg in
theorem load_ptrs (s : State) :
    let s' := runI iLoad s
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 128#64 ∧ s'.regs.regs 2#5 = s.regs.regs 2#5 + 128#64 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 128#64) (~~~(s.regs.regs 5#5)) true).2 := by
  sorry

end AesGcmKdw192
end
