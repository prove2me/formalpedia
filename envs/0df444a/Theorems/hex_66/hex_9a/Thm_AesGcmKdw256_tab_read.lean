-- Prove2me | Theorems.hex_66.hex_9a.Thm_AesGcmKdw256_tab_read
-- name    : AesGcmKdw256.tab_read
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:47:28.205287+00:00
-- url     : https://prove2.me/theorems/669a9de0-db74-5a17-ac10-af4f1390ffeb
-- title:
--   AesGcmKdw256.tab_read (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem tab_read (L : Layout g m0) {m : Memory} {b : Nat} (M : MemAt g m0 m b) (hb : b ≤ g.N)
--       (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
--       m.read128 (g.xiP + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw256.LG`, `AesGcmKdw256.Layout` and `AesGcmKdw256.MemAt` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.casc5_step`, `AesGcmKdw256.casc7_step`, `AesGcmKdw256_fin_step`, `AesGcmKdw256_stage2_step`, `AesGcmKdw256_stage3_step`, `AesGcmKdw256_stage4_step`, `AesGcmKdw256_stage5_step`, `AesGcmKdw256_stage6_step`, `AesGcmKdw256_stage7_step`, `AesGcmKdw256.tail_run_nl` and `AesGcmKdw256.tstart_step` of this split import it.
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
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem tab_read (L : Layout g m0) {m : Memory} {b : Nat} (M : MemAt g m0 m b) (hb : b ≤ g.N)
    (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
    m.read128 (g.xiP + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
  sorry

end

end AesGcmKdw256
end
