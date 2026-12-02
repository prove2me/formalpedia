-- Prove2me | Theorems.hex_77.hex_75.Thm_AesGcmDebianAll_Bs_sound_get_bs
-- name    : AesGcmDebianAll.Bs.sound_get_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:17.338372+00:00
-- url     : https://prove2.me/theorems/7775a9b9-283f-52e7-98a3-d631a1e08be1
-- title:
--   AesGcmDebianAll.Bs.sound_get_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem sound_get_bs (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
--       (n i f : Nat) (h : gt S n i = some f) : (V n).getLsbD i = ev V0 env f
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.SSt`, `AesGcmDebianAll.Bs.Sound`, `AesGcmDebianAll.Bs.VF`, `AesGcmDebianAll.Bs.ev` and `AesGcmDebianAll.Bs.gt` (definitions bundle `BsD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.layerL_pf_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem sound_get_bs (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (n i f : Nat) (h : gt S n i = some f) : (V n).getLsbD i = ev V0 env f := by
  sorry

end AesGcmDebianAll.Bs
end
