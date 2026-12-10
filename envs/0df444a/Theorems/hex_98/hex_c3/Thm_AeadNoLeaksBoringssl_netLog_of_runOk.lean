-- Prove2me | Theorems.hex_98.hex_c3.Thm_AeadNoLeaksBoringssl_netLog_of_runOk
-- name    : AeadNoLeaksBoringssl.netLog_of_runOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:58:48.723808+00:00
-- url     : https://prove2.me/theorems/98c35cf5-1d28-54f9-a7d8-f591e7ab1b0e
-- title:
--   No leaks over any sequence of calls — after thread exit the only live blocks are those the caller still holds
-- statement:
--   `netLog_of_runOk` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2), [`Libc_AllocLog`](https://prove2.me/theorems/6741e498-0d07-5519-b205-7e5ecaccb755)): for every list of calls `cs` and blocks `C'`, if `RunOk .none [] cs C'` then `NetLog [] (cs.flatMap Call.evs) C'`. A `Call` records the blocks the library holds for the thread before and after it, the blocks the caller handed in and those it received, and its allocator events; `RunOk` says: starting from no library block and no caller block, each call starts from the library blocks the previous one left, its events replayed from the library's blocks and those handed in leave exactly the library's blocks after and those handed out (`Call.Ok`, the log clause every contract of the mission gives), it hands in only blocks the caller holds and allocates at no address the caller still holds, and after the last call the library holds no block (the thread has exited, `thread_local_destructor` having freed what it held); `C'` is what the caller then holds. The conclusion: the whole log, replayed from no live block, leaves exactly `C'`. So every block live at the end is one the caller received (a context from `EVP_AEAD_CTX_new`, a block from `OPENSSL_malloc`) and did not hand back (to `EVP_AEAD_CTX_free`, `OPENSSL_free`): the library leaks nothing. A pure statement about logs; it combines with the goal's contracts, whose log clauses are `Call.Ok`.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), the allocation accounting of a thread's calls in sequence, ending with thread exit

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.netLog_of_runOk :
    ∀ (cs : List Call) (C' : Libc.AllocLog.Blocks),
      RunOk .none [] cs C' → Libc.AllocLog.NetLog [] (cs.flatMap Call.evs) C' := by
  sorry
