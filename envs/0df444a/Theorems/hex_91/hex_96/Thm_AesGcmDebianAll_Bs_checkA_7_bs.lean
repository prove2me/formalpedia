-- Prove2me | Theorems.hex_91.hex_96.Thm_AesGcmDebianAll_Bs_checkA_7_bs
-- name    : AesGcmDebianAll.Bs.checkA_7_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:13:13.005606+00:00
-- url     : https://prove2.me/theorems/91968433-e7b3-5d09-aaee-4b6ebe438557
-- title:
--   AesGcmDebianAll.Bs.checkA_7_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem checkA_7_bs : checkAj 7 = true
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.checkAj` (definitions bundle `BsD003` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.checkA_ok_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2e.hex_79.Def_BsD003

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

set_option maxRecDepth 100000 in
theorem checkA_7_bs : checkAj 7 = true := by
  sorry

end AesGcmDebianAll.Bs
end
