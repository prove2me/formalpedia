-- Prove2me | Theorems.hex_6c.hex_80.Thm_AeadNoLeaksBoringssl_internalOk_chacha20_poly1305_openv_detached
-- name    : AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_openv_detached
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-10T17:34:26.261686+00:00
-- url     : https://prove2.me/theorems/6c80b3f1-80b9-5b12-92c1-000d07489a2d
-- title:
--   e_chacha20poly1305.cc, chacha20_poly1305_openv_detached — writes only the outputs
-- statement:
--   `internalOk glueOpenvSym (glueOpenvSpec (fr "chacha20_poly1305_openv_detached") repC)`, in the mission's judgment (`internalOk`, bundle `AeadNoLeaksBoringssl_Spec`: for every CPU, environment and hooks with `EnvOk`, at any address).
--
--   Entered with the key, the iovecs, the nonce, the tag, the AAD chunks, a tag length between 1 and 16 and the library state `repC` with blocks `o`, the function returns with every output written, everything else given back unchanged and the library's blocks grown at most by the error state. With one iovec, the nonce, the AAD and, when `tagIn`, the tag may lie inside one run of caller-owned memory: the output, then the tag when `tb`, then bytes that are given back unchanged (`eb`). The tag inside the output is allowed because `EVP_AEAD_CTX_open_gather` allows it. Or the process ends for lack of memory, only when there is no room for creating what the error state lacks.
--
--   Like the public contracts of the mission it states only which memory the call may write, which library blocks it may create and how the allocator log replays (`libAfter … .grow`: at most the thread-local array and the error state); no ciphertext, plaintext, tag or return value is stated (those are stated by the ChaCha20-Poly1305 mission, whose contracts of the same functions these are weaker than by design).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: chacha20_poly1305_openv_detached

import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (glueOpenvSym)

theorem AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_openv_detached :
    internalOk glueOpenvSym (glueOpenvSpec (fr "chacha20_poly1305_openv_detached") repC) := by
  sorry
