-- Prove2me | Theorems.hex_93.hex_91.Thm_AeadNoLeaksBoringssl_publicOk_open_family
-- name    : AeadNoLeaksBoringssl.publicOk_open_family
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-08T22:58:26.182814+00:00
-- url     : https://prove2.me/theorems/9391bece-2887-544d-879b-ff767ff891aa
-- title:
--   aead.h, EVP_AEAD_CTX_openv_detached, openv, open and open_gather — openv frees its iovec copy; otherwise only the error state
-- statement:
--   For each AEAD $k$, four contracts under `publicOk` (bundle `AeadNoLeaksBoringssl_Spec`): each an export, with every byte its precondition owns or reads below $2^{48}$. `EVP_AEAD_CTX_openv_detached` (`ctxOpenvDetachedSpec`), `EVP_AEAD_CTX_openv` (`ctxOpenvSpec`), `EVP_AEAD_CTX_open` (`ctxOpenSpec`) and `EVP_AEAD_CTX_open_gather` (`ctxOpenGatherSpec`), entered with a context initialised for $k$, the library state `repC` with the blocks `o`, and their buffers in the shapes of bundle `ChachaPolyBoringssl_AeadSpecV2` (for `openv_detached` and `openv` iovecs and AAD chunks, the nonce and each AAD chunk on its own, owned or read-only, since their contracts list no region for `inside`, as in the ChaCha20-Poly1305 mission; for `open_gather` the tag at `in_tag`, the nonce and the AD each on its own or inside `out`, which `aead.h` does not forbid): they return with the outputs holding bytes of their lengths, every other buffer, the stack arguments and the context given back unchanged, and the library's blocks grown at most by the array and the error state, the log replaying exactly from `o`'s blocks to those after (`libAfter … .grow`). Or the process ends for lack of memory, only without room for what the call requests: for `openv` with more than 16 iovecs, none overlapping its output, and lengths adding up below $2^{64}$ (`OpenvAllocates`), the copy of the iovec array ($24 n + 8$ bytes) followed by creating the error state, or the latter alone; otherwise creating the error state. The copy, when `openv` makes it, is allocated and freed within the call: the replay ends without it. The plaintexts are stated by the ChaCha20-Poly1305 mission.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_openv_detached, EVP_AEAD_CTX_openv, EVP_AEAD_CTX_open, EVP_AEAD_CTX_open_gather)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOk_open_family :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOk "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) ∧
      publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOk "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  sorry
