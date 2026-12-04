-- Prove2me | Theorems.hex_b4.hex_27.Thm_ChachaPolyBoringssl_publicOk_open_family_detached_open_gather_v2
-- name    : ChachaPolyBoringssl.publicOk_open_family_detached_open_gather_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T16:49:58.240777+00:00
-- url     : https://prove2.me/theorems/b427372d-8c9b-5ae8-99ae-317fc9a992e3
-- title:
--   aead.h, EVP_AEAD_CTX_openv_detached, _open and _open_gather — decrypt exactly when the RFC 8439 tag matches, or fail with zeroed outputs (three conjuncts of publicOk_open_family_v2)
-- statement:
--   The first, third and fourth conjuncts of `ChachaPolyBoringssl.publicOk_open_family_v2` (id 63b6368c-2907-5b6f-82d4-2eab3af1288b), stated on their own: for each AEAD $k \in \{$`.chacha`, `.xchacha`$\}$, the exports `EVP_AEAD_CTX_openv_detached`, `EVP_AEAD_CTX_open` and `EVP_AEAD_CTX_open_gather` meet `ctxOpenvDetachedSpec`, `ctxOpenSpec` and `ctxOpenGatherSpec` with the frames `fr "EVP_AEAD_CTX_openv_detached"`, `fr "EVP_AEAD_CTX_open"`, `fr "EVP_AEAD_CTX_open_gather"` and the representation `repC`, under `publicOk` (bundle `ChachaPolyBoringssl_AeadSpecV2`). That statement's description of the three contracts applies verbatim: each decrypts into its outputs when the first `tl` bytes of $k$'s tag over the nonce, the AAD and the ciphertext equal the received tag. Otherwise it returns 0 with its outputs zeroed and the error its contract names pushed (`ctxOpenvDetErr`, `ctxOpenErr`, `ctxGatherErr`). For `open` and `open_gather`, the nonce and the AD may lie inside the output region.
--
--   It is published separately so that the proof of `publicOk_open_family_v2` can be split into pieces small enough for the verifier: `publicOk_open_family_v2` follows from this statement and `publicOk_open_family_openv_v2` by pairing their conjuncts.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, EVP_AEAD_CTX_openv_detached, EVP_AEAD_CTX_open, EVP_AEAD_CTX_open_gather; the first, third and fourth conjuncts of ChachaPolyBoringssl.publicOk_open_family_v2 (bundle ChachaPolyBoringssl_AeadSpecV2)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.publicOk_open_family_detached_open_gather_v2 :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOk "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  sorry
