-- Prove2me | Theorems.hex_b8.hex_cf.Thm_AeadNoLeaksBoringssl_publicOkAll_lifecycle_v2
-- name    : AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T15:07:38.880205+00:00
-- url     : https://prove2.me/theorems/b8cf7af3-67de-5750-a779-0b10c23c50b6
-- title:
--   aead.h, the context life cycle — EVP_AEAD_CTX_new hands the caller one block, EVP_AEAD_CTX_free frees it
-- statement:
--   For each AEAD $k$, six contracts under `publicOkAllV2` (bundle [`AeadNoLeaksBoringssl_SpecV2`](https://prove2.me/theorems/010cabc0-d9b3-5aab-9ed5-5f006aa8f683): `publicOkAll` with `EnvOkV2`, which is `EnvOk` and no GOT access to an undefined weak reference relaxed; contracts of bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)), each an export at any address, with the library state `repC` and the blocks `o` it holds for the thread:
--   - `EVP_AEAD_CTX_zero` (`ctxZeroSpec`): the 576 bytes at `ctx` zero, the trace unchanged.
--   - `EVP_AEAD_CTX_init` and `EVP_AEAD_CTX_init_with_direction` (`ctxInitSpec`), ghost `(o, c, kb, roK)`, entered with 576 bytes at `ctx`, `aead` $k$'s table and the key bytes `kb`: they return 1 with a context initialised for $k$ (`CtxOk`) when `key_len = 32` and `tag_len` $\le 16$ (0 meaning 16), the library's blocks unchanged, otherwise 0 with the context's `aead` pointer `NULL` and the library's blocks grown as by a lookup of the error state (`.create`: an error is pushed); the log replaying exactly (`libAfter`); or the process ends for lack of memory, only when the arguments are refused and there is no room for creating the error state.
--   - `EVP_AEAD_CTX_cleanup` (`ctxCleanupSpec`): the context's `aead` pointer set to `NULL`, the trace unchanged.
--   - `EVP_AEAD_CTX_new` (`ctxNewSpec`), ghost `(o, kb, roK)`: it returns $p$. If $p \ne$ `NULL`: `key_len = 32` and `tag_len` $\le 16$, $p$ is a context initialised for $k$ in an `OPENSSL_malloc` block of 576 bytes, below $2^{48}$, the library's blocks unchanged, and the log replays from `o`'s blocks to `o`'s blocks and the block $(p - 8, 584)$ handed to the caller. If $p$ is `NULL`: an error was pushed, so the library's blocks grow as by a lookup of the error state, the room counted after the 584-byte request when the arguments are refused (`.createAfter`), and the log replays to the library's blocks alone, so a context allocated by a failing call was freed. When the arguments are valid and a request for 584 bytes fits, $p \ne$ `NULL`. Or the process ends for lack of memory, only when the 584-byte request does not fit, or when the arguments are refused and the 584-byte request followed by creating the error state does not fit.
--   - `EVP_AEAD_CTX_free` (`ctxFreeSpec`), ghost `(o, p)`: entered with `ctx = p` `NULL`, or a context from `EVP_AEAD_CTX_new` (an `OPENSSL_malloc` block of 576 bytes whose `aead` pointer is `NULL` or one of the two tables), which the caller hands in; it returns with the library's blocks unchanged and the log replaying from `o`'s blocks and $(p - 8, 584)$ to exactly `o`'s blocks.
--
--   Second edition: stated under `EnvOkV2` because `EVP_AEAD_CTX_new` (when the arguments are refused) and `EVP_AEAD_CTX_free` free through `OPENSSL_free`, whose first contract was Disproved for a placement `EnvOk` admitted (`internalOkAll_OPENSSL_malloc_free_v2` says how).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_zero, EVP_AEAD_CTX_init, EVP_AEAD_CTX_init_with_direction, EVP_AEAD_CTX_cleanup, EVP_AEAD_CTX_new, EVP_AEAD_CTX_free)

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2 :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkAllV2 "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
      publicOkAllV2 "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
      publicOkAllV2 "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free") repC) := by
  sorry
