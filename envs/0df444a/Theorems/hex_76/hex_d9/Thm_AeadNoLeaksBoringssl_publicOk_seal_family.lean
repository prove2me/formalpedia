-- Prove2me | Theorems.hex_76.hex_d9.Thm_AeadNoLeaksBoringssl_publicOk_seal_family
-- name    : AeadNoLeaksBoringssl.publicOk_seal_family
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:58:15.834618+00:00
-- url     : https://prove2.me/theorems/76d981ed-7f2b-598a-ae21-87d3f1921bfb
-- title:
--   aead.h, EVP_AEAD_CTX_sealv, seal_scatter and seal — allocate only the thread's error state
-- statement:
--   For each AEAD $k$, three contracts under `publicOk` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): each an export, with every byte its precondition owns or reads below $2^{48}$. `EVP_AEAD_CTX_sealv` (`ctxSealvSpec`), `EVP_AEAD_CTX_seal_scatter` (`ctxSealScatterSpec`) and `EVP_AEAD_CTX_seal` (`ctxSealSpec`), entered with a context initialised for $k$, the library state `repC` with the blocks `o`, and their buffers in the shapes of bundle [`ChachaPolyBoringssl_AeadSpecV2`](https://prove2.me/theorems/2ee4e36a-7c4a-58a2-ab23-0bcb6fc382e7) (iovecs and AAD chunks for `sealv`, its nonce and each AAD chunk on its own, owned or read-only, since its contract lists no region for `inside`, as in the ChaCha20-Poly1305 mission; an input and output region, in place, separate or overlapping, with the nonce, the AD and for `seal_scatter` the extra input each on its own or inside the output region): they return with the outputs (`out`, `out_tag`, the 8-byte length cells) holding bytes of their lengths, every other buffer given back unchanged, the stack arguments given back, the context unchanged, and the library's blocks grown at most by the array and the error state, the log replaying exactly from `o`'s blocks to those after (`libAfter … .grow`). Or the process ends for lack of memory, only without room for creating the error state. None of them hands a block to the caller or keeps one; the ciphertexts and tags are stated by the ChaCha20-Poly1305 mission.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_sealv, EVP_AEAD_CTX_seal_scatter, EVP_AEAD_CTX_seal)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOk_seal_family :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOk "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") repC k) := by
  sorry
