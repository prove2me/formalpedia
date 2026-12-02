-- Prove2me | Theorems.hex_d6.hex_e6.Thm_AesGcmDebianAll_Bs_ev_env_bs
-- name    : AesGcmDebianAll.Bs.ev_env_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:17.12884+00:00
-- url     : https://prove2.me/theorems/d6e668b1-f031-505c-b8bb-6e313ad657de
-- title:
--   AesGcmDebianAll.Bs.ev_env_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem ev_env_bs (V0 : VF) (env : Nat → BitVec 128) (j i : Nat) (hj : j < 8) (hi : i < 128) :
--       ev V0 env (2 ^ (4096 + 128 * j + i)) = (env j).getLsbD i
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.VF` and `AesGcmDebianAll.Bs.ev` (definitions bundle `BsD000` of this split).
--
--   **Used by.** The proofs of `AesGcmDebianAll.Bs.layerL_pf_bs` and `AesGcmDebianAll.Bs.symRun_sound_bs` of this split import it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem ev_env_bs (V0 : VF) (env : Nat → BitVec 128) (j i : Nat) (hj : j < 8) (hi : i < 128) :
    ev V0 env (2 ^ (4096 + 128 * j + i)) = (env j).getLsbD i := by
  sorry

end AesGcmDebianAll.Bs
end
