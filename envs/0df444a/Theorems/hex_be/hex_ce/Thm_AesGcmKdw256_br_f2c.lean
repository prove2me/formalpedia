-- Prove2me | Theorems.hex_be.hex_ce.Thm_AesGcmKdw256_br_f2c
-- name    : AesGcmKdw256.br_f2c
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:45:09.268123+00:00
-- url     : https://prove2.me/theorems/bece4cff-1d56-5695-a6db-b3f3d5a1ccdb
-- title:
--   AesGcmKdw256.br_f2c (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw`):
--
--   ```lean
--   theorem br_f2c {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
--       (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
--       (hpc : s.pc = pl.base + BitVec.ofNat 64 56940)
--       (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
--       (k : Reach (P pl ex)
--         { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 57128 else 56944) } Q) :
--       Reach (P pl ex) s Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.P` and `AesGcmFw.Reach` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw256.tstart_step` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw256
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem br_f2c {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 56940)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 57128 else 56944) } Q) :
    Reach (P pl ex) s Q := by
  sorry

end AesGcmKdw256
end
