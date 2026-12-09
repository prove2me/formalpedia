-- Prove2me | Theorems.hex_8f.hex_8c.Thm_AeadNoLeaksBoringssl_publicOkAllV2_ctx_new
-- name    : AeadNoLeaksBoringssl.publicOkAllV2_ctx_new
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T21:08:14.50617+00:00
-- url     : https://prove2.me/theorems/8f8cb631-2615-591d-8d4c-f400ef7a05b9
-- title:
--   aead.h, EVP_AEAD_CTX_new — allocates one context block, or returns NULL having freed it
-- statement:
--   For each AEAD $k$, `publicOkAllV2 "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k)` (bundle `AeadNoLeaksBoringssl_SpecV2`: `publicOkAll` with `EnvOkV2`, which is `EnvOk` and no GOT access to an undefined weak reference relaxed; contract `ctxNewSpec` of bundle `AeadNoLeaksBoringssl_Spec`): an export at any address, with the library state `repC` and the blocks `o` it holds for the thread, ghost `(o, kb, roK)`. It returns $p$. If $p \ne$ `NULL`: `key_len = 32` and `tag_len` $\le 16$, $p$ is a context initialised for $k$ in an `OPENSSL_malloc` block of 576 bytes, below $2^{48}$, the library's blocks unchanged, and the log replays from `o`'s blocks to `o`'s blocks and the block $(p - 8, 584)$ handed to the caller. If $p$ is `NULL`: an error was pushed, so the library's blocks grow as by a lookup of the error state, the room counted after the 584-byte request when the arguments are refused (`.createAfter`), and the log replays to the library's blocks alone, so a context allocated by a failing call was freed. When the arguments are valid and a request for 584 bytes fits, $p \ne$ `NULL`. Or the process ends for lack of memory, only when the 584-byte request does not fit, or when the arguments are refused and the 584-byte request followed by creating the error state does not fit.
--
--   This is the `EVP_AEAD_CTX_new` conjunct of `AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2`, with the same `∀ k` binder, stated on its own so that its proof can be checked separately.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, lines 266-267: EVP_AEAD_CTX_new, the sixth conjunct of the mission milestone AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOkAllV2_ctx_new :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkAllV2 "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) := by
  sorry
