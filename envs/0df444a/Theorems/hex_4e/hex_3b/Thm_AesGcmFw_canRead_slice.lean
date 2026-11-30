-- Prove2me | Theorems.hex_4e.hex_3b.Thm_AesGcmFw_canRead_slice
-- name    : AesGcmFw.canRead_slice
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:15:09.446047+00:00
-- url     : https://prove2.me/theorems/4e3b9def-bcfe-5daa-9ed5-9721095191af
-- title:
--   AesGcmFw.canRead_slice (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmFw`, with `open Arm64 Arm64.Obj`, `open AesGcmDebian (leBytes)`):
--
--   ```lean
--   theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
--       (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true
--   ```
--
--   **Definitions.** The statement is written with `AesGcmFw.Readable` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, `AesGcmKdw192.front_run`, `AesGcmKdw192.run_mid`, `AesGcmKdw192.tail_run_nl`, `AesGcmKdw192.tstart_step`, `AesGcmKdw256.front_run`, `AesGcmKdw256.run_mid`, `AesGcmKdw256.tail_run_nl`, `AesGcmKdw256.tstart_step`, `AesGcmKdw.front_run`, `AesGcmKdw.loop_run`, `AesGcmKdw.stage1_step`, `AesGcmKdw.stage2_step`, `AesGcmKdw.stage3_step`, `AesGcmKdw.stage4_step`, `AesGcmKdw.stage5_step`, `AesGcmKdw.stage6_step`, `AesGcmKdw.stage7_step` and `AesGcmKdw.tstart_step` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  sorry

end AesGcmFw
end
