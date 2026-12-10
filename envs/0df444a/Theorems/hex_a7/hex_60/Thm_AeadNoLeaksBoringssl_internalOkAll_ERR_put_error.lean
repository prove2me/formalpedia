-- Prove2me | Theorems.hex_a7.hex_60.Thm_AeadNoLeaksBoringssl_internalOkAll_ERR_put_error
-- name    : AeadNoLeaksBoringssl.internalOkAll_ERR_put_error
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:57:14.925529+00:00
-- url     : https://prove2.me/theorems/a76085c6-ad02-5c9d-a1e5-96069d154a1f
-- title:
--   err.h, ERR_put_error — allocates only the thread's error state, when it has none
-- statement:
--   `internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC)` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): for every CPU, environment and hooks with `EnvOk`, `ERR_put_error(library, unused, reason, file, line)` (frame 4,256 bytes), ghost `o` (the blocks the library holds for the thread), entered with `libState repC env o` and the pool after the entry trace's log, returns with the library state holding some blocks `o'` and the pool after the new log, where (`libAfter … .create o [] []`):
--   - `o'` keeps `o`'s blocks and may add the thread-local array and the error state (`o.Le o'`);
--   - with a reliable threads interface and room for what creating the error state requests (`FitsSeq` of `o.missing`: 400 bytes, then 40 for an array if there is none), `o'` has an error state;
--   - the trace has grown by allocator events that, replayed from `o`'s blocks, leave exactly `o'`'s blocks, each allocation fresh.
--
--   Or the process ends for lack of memory, only when those requests do not fit. The error itself (the queue's contents) is stated by the ChaCha20-Poly1305 mission; here only what is allocated.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/err.h and crypto/err/err.cc (ERR_put_error, err_get_state)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_ERR_put_error :
    internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC) := by
  sorry
