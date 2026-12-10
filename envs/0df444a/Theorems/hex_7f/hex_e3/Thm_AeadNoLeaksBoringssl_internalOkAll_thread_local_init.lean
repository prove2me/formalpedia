-- Prove2me | Theorems.hex_7f.hex_e3.Thm_AeadNoLeaksBoringssl_internalOkAll_thread_local_init
-- name    : AeadNoLeaksBoringssl.internalOkAll_thread_local_init
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:56:39.355063+00:00
-- url     : https://prove2.me/theorems/7fe3ee65-7e21-5fc7-b301-b86098c17488
-- title:
--   thread_pthread.cc, thread_local_init — creates the thread-local key, allocating nothing
-- statement:
--   `internalOkAll ChachaPolyBoringsslV2.tliSym (tliSpec (fr "thread_local_init"))` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): for every CPU, environment and hooks with `EnvOk`, entered with the cells `g_thread_local_key_created` and `g_thread_local_key` and the C library's capacity for one more thread-specific data key (`onceP env`), `thread_local_init` (frame 4,112 bytes) returns with the trace unchanged and `onceQ env`: `g_thread_local_key_created = 1` and a key in `g_thread_local_key` created with destructor `thread_local_destructor`, the calling thread's value for it `NULL`; or, only when the threads interface is not reliable (`env.reliable = false`), `g_thread_local_key_created = 0`, the key cell unspecified and the capacity for a key kept. This is the effect `HooksOk` assumes of the routine `pthread_once` runs (`onceHookSpec`), so the assumption is discharged by the code. The trace clause says the routine allocates nothing.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/thread_pthread.cc (thread_local_init)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_thread_local_init :
    internalOkAll ChachaPolyBoringsslV2.tliSym (tliSpec (fr "thread_local_init")) := by
  sorry
