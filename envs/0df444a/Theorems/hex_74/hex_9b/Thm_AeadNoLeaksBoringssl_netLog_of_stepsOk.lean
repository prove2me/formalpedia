-- Prove2me | Theorems.hex_74.hex_9b.Thm_AeadNoLeaksBoringssl_netLog_of_stepsOk
-- name    : AeadNoLeaksBoringssl.netLog_of_stepsOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:58:59.632043+00:00
-- url     : https://prove2.me/theorems/749b069b-c67e-5d1a-9409-95c3020a3a55
-- title:
--   No leaks and no growth on the trace of any sequence of calls — the allocator events the calls added leave live only the blocks the caller holds and the library's blocks for the thread
-- statement:
--   `netLog_of_stepsOk` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2), [`Libc_AllocLog`](https://prove2.me/theorems/6741e498-0d07-5519-b205-7e5ecaccb755)): for every allocation log `L0`, list of calls `cs`, library blocks `of`, blocks `C'` and allocation log `Lf`, if `StepsOk .none [] L0 cs of C' Lf` then `Lf = L0 ++ L` for some events `L` with `NetLog [] L (of.blocks ++ C')`. A `Step` is one call from a machine state `s0` to a state `sf`, with the blocks the library holds for the thread before and after it, the blocks the caller handed in and those it received. `StepsOk` says: starting from no library block, no caller block and the allocation log `L0`, each call starts from the library blocks the previous one left and from the allocation log of the trace the previous one ended with (`L0` for the first call; no allocator event is recorded between calls), meets the log clause every contract of the mission gives (`Step.Ok`, that is `LogsNet`: the trace grew by allocator events only, each allocation fresh in the whole log, and these events, replayed from the library's blocks and those handed in, leave exactly the library's blocks after and those handed out), and hands in only blocks the caller holds; after the last call the library holds the blocks `of`, the caller holds `C'` and the allocation log is `Lf`. The conclusion: the allocation log at the end is the one at the start followed by events that, replayed from no live block, leave exactly the library's blocks `of` and the caller's blocks `C'`. The library's blocks for a thread are at most its 40-byte thread-local array and its 400-byte error state (`TlBlocks`), so after any number of calls every other block the calls allocated and left live is one the caller received (a context from `EVP_AEAD_CTX_new`, a block from `OPENSSL_malloc`) and did not hand back (to `EVP_AEAD_CTX_free`, `OPENSSL_free`): memory does not grow with the number of calls. After a thread exit whose destructor frees what the library holds (`thread_local_destructor`; its contract allows it to free nothing only when the threads interface is not reliable, a `pthread_mutex_lock` failure), `of` is `.none` and only the caller's blocks are live. Unlike `netLog_of_runOk`, whose calls carry their events as data and end with thread exit, this statement is about the execution trace itself, holds after every call, and does not assume that a call allocates at no address the caller holds (`LogsNet`'s freshness gives it). The statement does not mention the contracts: it applies to any sequence of calls whose postconditions give these log clauses, as the goal's contracts do. Blocks allocated and freed within a single call (such as `EVP_AEAD_CTX_openv`'s copy of more than 16 iovecs) are not counted between calls.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), the allocation accounting of a thread's calls in sequence, on the execution trace, ending with thread exit

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.netLog_of_stepsOk :
    ∀ (L0 : List Libc.AllocLog.AllocEv) (cs : List Step) (of : TlBlocks) (C' : Libc.AllocLog.Blocks)
      (Lf : List Libc.AllocLog.AllocEv),
      StepsOk .none [] L0 cs of C' Lf → ∃ L, Lf = L0 ++ L ∧ Libc.AllocLog.NetLog [] L (of.blocks ++ C') := by
  sorry
