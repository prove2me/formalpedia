-- Prove2me | Theorems.hex_4d.hex_47.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_get_set_thread_local
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_get_set_thread_local
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:56:53.877681+00:00
-- url     : https://prove2.me/theorems/4d47263f-06b7-543c-a7eb-46d37979ed26
-- title:
--   thread_pthread.cc, CRYPTO_get_thread_local and CRYPTO_set_thread_local — the thread-local array is the only block they keep
-- statement:
--   Two contracts (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)), each under `internalOkAll`, for the slot `OPENSSL_THREAD_LOCAL_ERR` (index 0) that the error queue uses, with the thread-local layer `tlState env o` holding the blocks `o`:
--   - `getTlSpec` (`CRYPTO_get_thread_local`, frame 4,128 bytes): entered with `w0 = 0`, it returns the error state's address (`o.errAddr`, `NULL` without one) with the layer unchanged and the trace unchanged.
--   - `setTlSpec` (`CRYPTO_set_thread_local(0, e, err_state_free)`, frame 4,192 bytes), ghost `(o, e)`: entered with `o` holding no error state, `x1 = e` an error state handed in (`errState`: a 400-byte block), `x2 = err_state_free`, the allocator's pool and `errno`. It returns 1 with the layer holding an error state at $e$, or 0 with no error state, only when the threads interface is not reliable or there is no array and a request for 40 bytes does not fit. Either way the library's blocks only grow (`o.Le o'`), and the trace has grown by allocator events that, replayed from `o`'s blocks and the block $(e, 400)$, leave exactly the layer's blocks `o'`: on failure the state is freed (by `err_state_free`, run as program code), and so is a newly allocated array when `pthread_setspecific` fails. The process may end for lack of memory only when there is no array and a request for 40 bytes does not fit.
--
--   `pthread_mutex_lock` failing after the array is installed leaves the array (`o' = array a`): the 0 return with an array is admitted only when the threads interface is not reliable.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/thread_pthread.cc (CRYPTO_get_thread_local, CRYPTO_set_thread_local)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_get_set_thread_local :
    internalOkAll ChachaPolyBoringsslV2.getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll ChachaPolyBoringsslV2.setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")) := by
  sorry
