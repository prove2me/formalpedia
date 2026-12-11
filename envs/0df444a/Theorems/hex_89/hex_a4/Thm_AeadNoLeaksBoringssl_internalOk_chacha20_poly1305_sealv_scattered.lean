-- Prove2me | Theorems.hex_89.hex_a4.Thm_AeadNoLeaksBoringssl_internalOk_chacha20_poly1305_sealv_scattered
-- name    : AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv_scattered
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T04:46:36.188521+00:00
-- url     : https://prove2.me/theorems/89a49a23-19e7-533b-802c-0857f85c2a60
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_sealv — the case of three or more iovecs or two or more AAD chunks
-- statement:
--   `internalOk glueSealvSym` of `glueSealvSpec` with one more precondition: there are more than two iovecs or more than one AAD chunk. In the mission's judgment (`internalOk`, bundle `AeadNoLeaksBoringssl_Spec`: for every CPU, environment and hooks with `EnvOk`, at any address).
--
--   These are the calls the function does not hand to the assembly kernel: it computes the tag with `CRYPTO_poly1305_*` and encrypts piece by piece with `CRYPTO_chacha_20`. The conclusion is that of `glueSealvSpec`: the outputs, the tag and the tag length are written, nothing else of the caller's, and the library's blocks grow at most by the error state; or the process ends for lack of memory, only when there is no room for creating what the error state lacks.
--
--   It is a separate step of the proof of `internalOk_chacha20_poly1305_sealv`, so that the full contract can be checked in two smaller pieces.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: chacha20_poly1305_sealv, the C path (more than two iovecs or more than one AAD chunk)

import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (glueSealvSym)

theorem AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv_scattered :
    internalOk glueSealvSym (fun cpu env =>
      let S := glueSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env
      { S with pre := fun x s0 => ⌜2 < x.2.2.2.1.vs.length ∨ 1 < x.2.2.2.1.as.length⌝ ∗ S.pre x s0 }) := by
  sorry
