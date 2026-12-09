-- Prove2me | Theorems.hex_d1.hex_d1.Thm_AeadNoLeaksBoringssl_internalOkAll_OPENSSL_malloc_exact
-- name    : AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_exact
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T20:16:01.758287+00:00
-- url     : https://prove2.me/theorems/d1d11818-ade0-5cbf-b71a-6e0d85c73720
-- title:
--   mem.h, OPENSSL_malloc — a successful call appends exactly one malloc event
-- statement:
--   `internalOkAll "OPENSSL_malloc" (opensslMallocExactSpec (fr "OPENSSL_malloc") repC)` (bundles `AeadNoLeaksBoringssl_Spec` and `AeadNoLeaksBoringssl_MallocExact`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, `OPENSSL_malloc(n)` returns with the postcondition of `opensslMallocExactSpec`, the stack pointer and callee-saved registers restored and the frame (4,288 bytes) untouched, or the process ends for lack of memory in the cases the contract names. When it returns $p \ne$ `NULL`, the trace it leaves is the entry trace followed by the single event `malloc` of the block $(p - 8, n + 8)$, the block was not live before, and $p$ is an `OPENSSL_malloc` block with $n$ owned bytes below $2^{48}$; when it returns `NULL`, the library's blocks grow as by a lookup of the error state, exactly as in `opensslMallocSpec`.
--
--   This is stated with `internalOkAll`, whose environment condition `EnvOk` is weaker than the `EnvOkV2` of the mission's second-edition statements. The exact log is what the proof of `EVP_AEAD_CTX_new`'s `NULL` branch needs: the room it counts after the 584-byte context request is a statement about the allocator's capacity at the log the call leaves, which `opensslMallocSpec` does not pin down.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/mem.h, lines 37-40 (OPENSSL_malloc): the exact-log form of the mission contract, a step of the proof of EVP_AEAD_CTX_new

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_7d.hex_0c.Def_AeadNoLeaksBoringssl_MallocExact

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_exact :
    internalOkAll "OPENSSL_malloc" (opensslMallocExactSpec (fr "OPENSSL_malloc") repC) := by
  sorry
