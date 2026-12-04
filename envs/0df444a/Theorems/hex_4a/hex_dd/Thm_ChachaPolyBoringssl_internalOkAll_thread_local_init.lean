-- Prove2me | Theorems.hex_4a.hex_dd.Thm_ChachaPolyBoringssl_internalOkAll_thread_local_init
-- name    : ChachaPolyBoringssl.internalOkAll_thread_local_init
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T02:13:00.581206+00:00
-- url     : https://prove2.me/theorems/4adde12b-b82d-5d4b-9d9c-ee88a0d6ed0f
-- title:
--   thread_pthread.cc, thread_local_init — creates the thread-local key, or records that it could not
-- statement:
--   Total correctness of the static `thread_local_init()` of `crypto/thread_pthread.cc` (symbol `tliSym`), not exported, under `internalOkAll` with `tliSpec` and a stack frame of 4,112 bytes (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched. No arguments and no ghost.
--   - **Before:** `onceP`: the 4 bytes of `g_thread_local_key_created` and the 4 bytes of `g_thread_local_key`, owned, of any content.
--   - **After:** `onceQ`: either `g_thread_local_key_created` $= 1$ and `g_thread_local_key` holds a key $k$ of the threads interface created with the destructor `thread_local_destructor` (at `addr pl tldSym`) and the value `NULL` for the calling thread (`T.tsd k d 0`); or, only when the C library is not reliable (`env.reliable` false), `g_thread_local_key_created` $= 0$ and the key's 4 bytes unspecified.
--
--   `onceP` and `onceQ env` are the effect the `pthread_once` hook contract assumes of this routine (`onceHookSpec env`, part of `EnvOk`). With a reliable C library, whose `pthread_key_create` returns 0 (`keyCreateNoFailSpec`), the contract admits only the first outcome: the key is created.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/thread_pthread.cc (thread_local_init)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_thread_local_init :
    internalOkAll tliSym (tliSpec (fr "thread_local_init")) := by
  sorry
