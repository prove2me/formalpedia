-- Prove2me | Theorems.hex_5f.hex_5c.Thm_AesGcmKdw256_in_block
-- name    : AesGcmKdw256.in_block
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:46:36.657526+00:00
-- url     : https://prove2.me/theorems/5f5ce726-15c6-5b75-8be2-81834c55dc7d
-- title:
--   AesGcmKdw256.in_block (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
--       (hk : k ≤ j) (hj : j < g.N) :
--       leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw256.LG`, `AesGcmKdw256.Layout` and `AesGcmKdw256.MemAt` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.at_of_load`, `AesGcmKdw256_loop_run`, `AesGcmKdw256.run_mid`, `AesGcmKdw256_stage1_step`, `AesGcmKdw256_stage2_step`, `AesGcmKdw256_stage3_step`, `AesGcmKdw256_stage4_step`, `AesGcmKdw256_stage5_step`, `AesGcmKdw256_stage6_step`, `AesGcmKdw256_stage7_step`, `AesGcmKdw256.tail_run_nl` and `AesGcmKdw256.tstart_step` of this split import it.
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

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  sorry

end

end AesGcmKdw256
end
