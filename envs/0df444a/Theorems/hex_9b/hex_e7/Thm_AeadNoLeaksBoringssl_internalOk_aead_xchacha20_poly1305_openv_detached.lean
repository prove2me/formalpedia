-- Prove2me | Theorems.hex_9b.hex_e7.Thm_AeadNoLeaksBoringssl_internalOk_aead_xchacha20_poly1305_openv_detached
-- name    : AeadNoLeaksBoringssl.internalOk_aead_xchacha20_poly1305_openv_detached
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-10T17:34:04.930456+00:00
-- url     : https://prove2.me/theorems/9be7ebe4-d9b4-5ce6-baa8-77e54ee81ead
-- title:
--   e_chacha20poly1305.cc, aead_xchacha20_poly1305_openv_detached — writes only the outputs
-- statement:
--   `internalOk xOpenvSym (xOpenvLeafSpec (fr "aead_xchacha20_poly1305_openv_detached") repC)`, in the mission's judgment (`internalOk`, bundle `AeadNoLeaksBoringssl_Spec`: for every CPU, environment and hooks with `EnvOk`, at any address).
--
--   The XChaCha20-Poly1305 method behind `EVP_AEAD_CTX_open`: entered with a context initialised for XChaCha20-Poly1305 and the arguments of the glue openv_detached, in the same buffer shapes (including the tag inside the output run, `tagIn`), it returns with every output written, everything else given back unchanged and the library's blocks grown at most by the error state. Or the process ends for lack of memory, only when there is no room for creating what the error state lacks.
--
--   Like the public contracts of the mission it states only which memory the call may write, which library blocks it may create and how the allocator log replays (`libAfter … .grow`: at most the thread-local array and the error state); no ciphertext, plaintext, tag or return value is stated (those are stated by the ChaCha20-Poly1305 mission, whose contracts of the same functions these are weaker than by design).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: aead_xchacha20_poly1305_openv_detached

import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (xOpenvSym)

theorem AeadNoLeaksBoringssl.internalOk_aead_xchacha20_poly1305_openv_detached :
    internalOk xOpenvSym (xOpenvLeafSpec (fr "aead_xchacha20_poly1305_openv_detached") repC) := by
  sorry
