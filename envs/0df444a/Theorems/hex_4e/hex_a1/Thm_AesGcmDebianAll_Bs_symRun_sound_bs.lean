-- Prove2me | Theorems.hex_4e.hex_a1.Thm_AesGcmDebianAll_Bs_symRun_sound_bs
-- name    : AesGcmDebianAll.Bs.symRun_sound_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:18.202192+00:00
-- url     : https://prove2.me/theorems/4ea14423-5fe4-5283-ac13-a4e2014cf504
-- title:
--   AesGcmDebianAll.Bs.symRun_sound_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem symRun_sound_bs (V0 : VF) (env : Nat → BitVec 128) (ops : List VOp) (S : SSt) (V : VF)
--       (hS : Sound V0 env S V) : Sound V0 env (symRun ops S) (runOps env ops V)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.SSt`, `AesGcmDebianAll.Bs.Sound`, `AesGcmDebianAll.Bs.VF`, `AesGcmDebianAll.Bs.VOp`, `AesGcmDebianAll.Bs.runOps` and `AesGcmDebianAll.Bs.symRun` (definitions bundle `BsD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.layerL_pf_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section

attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem symRun_sound_bs (V0 : VF) (env : Nat → BitVec 128) (ops : List VOp) (S : SSt) (V : VF)
    (hS : Sound V0 env S V) : Sound V0 env (symRun ops S) (runOps env ops V) := by
  sorry

end AesGcmDebianAll.Bs
end
