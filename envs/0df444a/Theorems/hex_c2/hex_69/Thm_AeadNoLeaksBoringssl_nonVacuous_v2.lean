-- Prove2me | Theorems.hex_c2.hex_69.Thm_AeadNoLeaksBoringssl_nonVacuous_v2
-- name    : AeadNoLeaksBoringssl.nonVacuous_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T15:08:00.911139+00:00
-- url     : https://prove2.me/theorems/c26932ee-80f9-5c49-8e3d-37b8ea71c14b
-- title:
--   Non-vacuity — a CPU, a placement of the library and a working C library with room to allocate meet every hook contract together
-- statement:
--   `NonVacuousV2` (bundle [`AeadNoLeaksBoringssl_SpecV2`](https://prove2.me/theorems/010cabc0-d9b3-5aab-9ed5-5f006aa8f683)): there exist a CPU, an environment (a placement of the library, an allocator with an allocation log, a threads interface with a capacity for new keys, the address of `errno` and the flag `reliable`) with `env.reliable = true`, and a hook table `externs` with `EnvOkV2 cpu env externs`, the hypothesis of the goal's contracts, `LibcWorks env externs` (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)), and `StartOk env externs`: one state, the library's code loaded in its memory, whose memory holds, all separately at once, the load image of the writable data objects, the C library's capacity for one more key, the allocator's pool after the empty log, the thread's `errno`, the read-only data objects and the weak references' GOT slots, and 8,192 bytes of stack below an aligned `sp`, with no allocator event in its trace (a state a thread's first call starts from, by `InitOk`). The same CPU and hooks then also satisfy `EnvOkV2` for that environment with `reliable` false, which asks less; and `EnvOkV2` implies `EnvOk`, the hypothesis of the milestones stated with bundle `AeadNoLeaksBoringssl_Spec`'s judgments. `EnvOkV2` is `EnvOk` and `WeakGotUnrelaxed env.pl`: no GOT pair of the text block whose symbol is a weak reference the placement leaves undefined is relaxed (the only such pair is `OPENSSL_free`'s load of `OPENSSL_memory_free`). `EnvOk` is the conjunction of: the CPU reports FP and Advanced SIMD (`CpuOk`); `lib.Placeable env.pl`; `Link.PlacedLib.LinkOk lib env.pl externs`; `OPENSSL_memory_alloc` and `OPENSSL_memory_free` undefined; 40-byte mutexes; `HooksOk` (`malloc`, `calloc`, `free` meeting bundle [`Libc_AllocLog`](https://prove2.me/theorems/6741e498-0d07-5519-b205-7e5ecaccb755)'s contracts for the environment's allocator, and every other hook, `memset`, `memmove`, `__errno_location`, `pthread_once` with the routine `thread_local_init`'s effect, `pthread_key_create`, `pthread_getspecific`, `pthread_setspecific`, `pthread_mutex_lock`, `pthread_mutex_unlock`, meeting its shared contract and leaving the trace unchanged); and `ReliableHooks` (`pthread_key_create`, `pthread_setspecific` and `pthread_mutex_lock` return 0).
--
--   `LibcWorks env externs`: after any log of at most 1,024 events, a request fits when it and the log's allocations total at most 65,536 bytes; `malloc(584)` can return a non-`NULL` block on an empty log; `pthread_key_create` can return 0; `pthread_setspecific` can set a key's value from `NULL` to a nonzero value and return 0; `pthread_mutex_lock` can return 0 (each from some state meeting the hook's precondition, `HookCanSucceed`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), the hypotheses of every contract of the mission hold together

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.nonVacuous_v2 :
    NonVacuousV2 := by
  sorry
