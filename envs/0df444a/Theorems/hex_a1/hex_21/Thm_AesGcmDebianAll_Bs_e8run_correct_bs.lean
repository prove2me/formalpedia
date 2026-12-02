-- Prove2me | Theorems.hex_a1.hex_21.Thm_AesGcmDebianAll_Bs_e8run_correct_bs
-- name    : AesGcmDebianAll.Bs.e8run_correct_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:40.005983+00:00
-- url     : https://prove2.me/theorems/a121b757-61b9-5772-8cc5-ade11753e8b0
-- title:
--   AesGcmDebianAll.Bs.e8run_correct_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem e8run_correct_bs (key : List (BitVec 8)) (hkey : KeyLenOk key.length)
--       (b : Nat → List (BitVec 8)) (hb : ∀ r, r < 8 → (b r).length = 16) (V : VF)
--       (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes (rk key 0)))
--       (h9 : V 9 = cM0SR) :
--       ∀ r, r < 8 →
--         bytesOf (e8run (rounds key.length) V (fun i j => kplane (rv32 (vOfBytes (rk key i))) j)
--           cSR cSRM0 (vOfBytes (rk key (rounds key.length)) ^^^ rep8 0x63#8) (outReg r)) =
--           encrypt key (b r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.VF`, `AesGcmDebianAll.Bs.bytesOf`, `AesGcmDebianAll.Bs.cM0SR`, `AesGcmDebianAll.Bs.cSR`, `AesGcmDebianAll.Bs.cSRM0`, `AesGcmDebianAll.Bs.e8run`, `AesGcmDebianAll.Bs.kplane`, `AesGcmDebianAll.Bs.outReg`, `AesGcmDebianAll.Bs.rep8`, `AesGcmDebianAll.Bs.rk`, `AesGcmDebianAll.Bs.rv32` and `AesGcmDebianAll.Bs.vOfBytes` (definitions bundle `BsD000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.Main.big_loop_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem e8run_correct_bs (key : List (BitVec 8)) (hkey : KeyLenOk key.length)
    (b : Nat → List (BitVec 8)) (hb : ∀ r, r < 8 → (b r).length = 16) (V : VF)
    (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes (rk key 0)))
    (h9 : V 9 = cM0SR) :
    ∀ r, r < 8 →
      bytesOf (e8run (rounds key.length) V (fun i j => kplane (rv32 (vOfBytes (rk key i))) j)
        cSR cSRM0 (vOfBytes (rk key (rounds key.length)) ^^^ rep8 0x63#8) (outReg r)) =
        encrypt key (b r) := by
  sorry

end AesGcmDebianAll.Bs
end
