-- Prove2me | Theorems.hex_92.hex_45.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2_detached_open_gather
-- name    : AeadNoLeaksBoringssl.publicOk_open_family_v2_detached_open_gather
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-10T17:33:59.588539+00:00
-- url     : https://prove2.me/theorems/9245def3-c983-588b-843b-cf2d69715400
-- title:
--   aead.h, EVP_AEAD_CTX_openv_detached, open and open_gather — write only the outputs
-- statement:
--   For each AEAD $k$, three contracts under `publicOkV2` (bundle `AeadNoLeaksBoringssl_SpecV2`; contracts of bundle `AeadNoLeaksBoringssl_Spec`): `EVP_AEAD_CTX_openv_detached` (`ctxOpenvDetachedSpec`), `EVP_AEAD_CTX_open` (`ctxOpenSpec`) and `EVP_AEAD_CTX_open_gather` (`ctxOpenGatherSpec`). Each is entered with a context initialised for $k$, the library state `repC` with the blocks `o` and its buffers; for `open_gather` the tag at `in_tag`, the nonce and the AD may each be on its own or inside `out`. Each returns with the outputs holding bytes of their lengths, every other buffer, the stack arguments and the context given back unchanged, and the library's blocks grown at most by the error state, the log replaying exactly (`libAfter … .grow`). Or the process ends for lack of memory, only when there is no room for creating the error state.
--
--   These are three of the four conjuncts of the milestone `AeadNoLeaksBoringssl.publicOk_open_family_v2`; the fourth is `publicOk_open_family_v2_openv`.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h: EVP_AEAD_CTX_openv_detached, _open and _open_gather, three conjuncts of the mission milestone AeadNoLeaksBoringssl.publicOk_open_family_v2

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOk_open_family_v2_detached_open_gather :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkV2 "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  sorry
