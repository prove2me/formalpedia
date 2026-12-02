-- Prove2me | Theorems.hex_6a.hex_96.Thm_AesGcmDebianAll_Bs_rnd_last_bs
-- name    : AesGcmDebianAll.Bs.rnd_last_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:44.195151+00:00
-- url     : https://prove2.me/theorems/6a964409-65b2-52e2-9b9f-aa217adefa8d
-- title:
--   AesGcmDebianAll.Bs.rnd_last_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem rnd_last_bs (K : Nat → Nat → BitVec 128) (nr i : Nat) (V : VF) (s : Nat → List (BitVec 8))
--       (hs : ∀ r, r < 8 → (s r).length = 16) (k : List (BitVec 8)) (hk : k.length = 16)
--       (hK : K i = fun j => kplane (rv32 (vOfBytes k)) j) (hi : i + 1 = nr)
--       (h : Rep qmap sboxRegs V (fun r => x63 (subBytes (shiftRows (s r))))) :
--       Rep id sboxRegs (rnd K cSR cSRM0 nr V i)
--         (fun r => x63 (subBytes (shiftRows (xorBytes (mixColumns (shiftRows (subBytes (s r)))) k))))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.Rep`, `AesGcmDebianAll.Bs.VF`, `AesGcmDebianAll.Bs.cSR`, `AesGcmDebianAll.Bs.cSRM0`, `AesGcmDebianAll.Bs.kplane`, `AesGcmDebianAll.Bs.qmap`, `AesGcmDebianAll.Bs.rnd`, `AesGcmDebianAll.Bs.rv32`, `AesGcmDebianAll.Bs.sboxRegs` and `AesGcmDebianAll.Bs.vOfBytes` (definitions bundle `BsD000` of this split); `AesGcmDebianAll.Bs.x63` (definitions bundle `BsD001` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.e8run_correct_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001

section

attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem rnd_last_bs (K : Nat → Nat → BitVec 128) (nr i : Nat) (V : VF) (s : Nat → List (BitVec 8))
    (hs : ∀ r, r < 8 → (s r).length = 16) (k : List (BitVec 8)) (hk : k.length = 16)
    (hK : K i = fun j => kplane (rv32 (vOfBytes k)) j) (hi : i + 1 = nr)
    (h : Rep qmap sboxRegs V (fun r => x63 (subBytes (shiftRows (s r))))) :
    Rep id sboxRegs (rnd K cSR cSRM0 nr V i)
      (fun r => x63 (subBytes (shiftRows (xorBytes (mixColumns (shiftRows (subBytes (s r)))) k)))) := by
  sorry

end AesGcmDebianAll.Bs
end
