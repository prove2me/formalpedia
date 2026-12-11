-- Prove2me | Theorems.hex_95.hex_f8.Thm_AeadNoLeaksBoringssl_internalOkAll_chacha20_poly1305_openv_detached_state
-- name    : AeadNoLeaksBoringssl.internalOkAll_chacha20_poly1305_openv_detached_state
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T01:19:26.622723+00:00
-- url     : https://prove2.me/theorems/95f827ab-b862-541a-af3a-edd6fb820f3f
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_openv_detached — writes only the outputs; no bound on the library state
-- statement:
--   `internalOkAll glueOpenvSym (glueOpenvStateSpec (fr "chacha20_poly1305_openv_detached") repC)` (bundles `AeadNoLeaksBoringssl_Spec` and `AeadNoLeaksBoringssl_LeavesState`): the contract of `internalOk_chacha20_poly1305_openv_detached` with the bound that every owned byte lies below $2^{48}$ placed on everything except the library state. It therefore implies `internalOk_chacha20_poly1305_openv_detached`, and it is the form the heap path of `EVP_AEAD_CTX_openv` can use, since after `OPENSSL_malloc` the allocator's pool has no known bound.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: chacha20_poly1305_openv_detached, no bound on the library state

import Definitions.hex_50.hex_4c.Def_AeadNoLeaksBoringssl_LeavesState

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (glueOpenvSym)

theorem AeadNoLeaksBoringssl.internalOkAll_chacha20_poly1305_openv_detached_state :
    internalOkAll glueOpenvSym (glueOpenvStateSpec (fr "chacha20_poly1305_openv_detached") repC) := by
  sorry
