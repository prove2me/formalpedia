-- Prove2me | Theorems.hex_9c.hex_eb.Thm_AeadNoLeaksBoringssl_publicOkAllV2_lifecycle_rest
-- name    : AeadNoLeaksBoringssl.publicOkAllV2_lifecycle_rest
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T21:06:41.552114+00:00
-- url     : https://prove2.me/theorems/9ceb0b44-742d-54b9-be20-a3377e6d1b79
-- title:
--   aead.h, the context life cycle — zero, init, init_with_direction, cleanup and free
-- statement:
--   For each AEAD $k$, five contracts under `publicOkAllV2` (bundle `AeadNoLeaksBoringssl_SpecV2`: `publicOkAll` with `EnvOkV2`, which is `EnvOk` and no GOT access to an undefined weak reference relaxed; contracts of bundle `AeadNoLeaksBoringssl_Spec`), each an export at any address, with the library state `repC` and the blocks `o` it holds for the thread:
--   - `EVP_AEAD_CTX_zero` (`ctxZeroSpec`): the 576 bytes at `ctx` zero, the trace unchanged.
--   - `EVP_AEAD_CTX_init` and `EVP_AEAD_CTX_init_with_direction` (`ctxInitSpec`), ghost `(o, c, kb, roK)`, entered with 576 bytes at `ctx`, `aead` $k$'s table and the key bytes `kb`: they return 1 with a context initialised for $k$ (`CtxOk`) when `key_len = 32` and `tag_len` $\le 16$ (0 meaning 16), the library's blocks unchanged, otherwise 0 with the context's `aead` pointer `NULL` and the library's blocks grown as by a lookup of the error state (`.create`: an error is pushed); the log replaying exactly (`libAfter`); or the process ends for lack of memory, only when the arguments are refused and there is no room for creating the error state.
--   - `EVP_AEAD_CTX_cleanup` (`ctxCleanupSpec`): the context's `aead` pointer set to `NULL`, the trace unchanged.
--   - `EVP_AEAD_CTX_free` (`ctxFreeSpec`), ghost `(o, p)`: entered with `ctx = p` `NULL`, or a context from `EVP_AEAD_CTX_new` (an `OPENSSL_malloc` block of 576 bytes whose `aead` pointer is `NULL` or one of the two tables), which the caller hands in; it returns with the library's blocks unchanged and the log replaying from `o`'s blocks and $(p - 8, 584)$ to exactly `o`'s blocks.
--
--   These are the contracts of `AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2` other than that of `EVP_AEAD_CTX_new`, which is `publicOkAllV2_ctx_new`; the statement is the corresponding sub-conjunction, with the same `∀ k` binder (`EVP_AEAD_CTX_zero`, `_cleanup` and `_free` do not use `k`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, lines 260-263 and 272-273: EVP_AEAD_CTX_zero, _init, _init_with_direction, _cleanup and _free, five of the six conjuncts of the mission milestone AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOkAllV2_lifecycle_rest :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkAllV2 "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
      publicOkAllV2 "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") repC k) ∧
      publicOkAllV2 "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
      publicOkAllV2 "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free") repC) := by
  sorry
