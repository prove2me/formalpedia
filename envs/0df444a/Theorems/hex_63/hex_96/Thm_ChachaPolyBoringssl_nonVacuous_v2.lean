-- Prove2me | Theorems.hex_63.hex_96.Thm_ChachaPolyBoringssl_nonVacuous_v2
-- name    : ChachaPolyBoringssl.nonVacuous_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:28:01.609237+00:00
-- url     : https://prove2.me/theorems/63969a32-5ca0-5c5b-bee5-9052c950ba92
-- title:
--   Non-vacuity — a CPU, a placement of the library and a working C library meeting every hook contract exist together
-- statement:
--   `NonVacuous` (bundle `ChachaPolyBoringssl_AeadSpecV2`): there exist a CPU, an environment (a placement of the library, an allocator, a threads interface with a capacity for new keys, the address of `errno` and the flag `reliable`) with `env.reliable = true`, and a hook table `externs` with `EnvOk cpu env externs`, the hypothesis of every contract of the mission, and `LibcWorks env externs`. The same CPU and hooks then also satisfy `EnvOk` for that environment with `reliable` false, which asks less, so the hypotheses of both forms of the contracts can hold. `EnvOk` is the conjunction of:
--   - `CpuOk`: the CPU reports FP and Advanced SIMD (`AT_HWCAP` bits 0 and 1);
--   - `lib.Placeable env.pl`: the placement satisfies the library's relocations;
--   - `Link.PlacedLib.LinkOk lib env.pl externs`: the library is laid out as a real link lays it out;
--   - the weak references `OPENSSL_memory_alloc` and `OPENSSL_memory_free` are undefined (`undefWeak`);
--   - the threads interface has 40-byte mutexes (`T.mutexBytes = 40`, musl's `pthread_mutex_t`);
--   - `HooksOk`: the hooks call functions meeting the shared contracts for this allocator, threads interface and `errno`: `memset` (`cryptoMemsetSpec`); `memmove` as a copy between disjoint buffers from owned or read-only memory and within one buffer (`cryptoMemcpySpec`, `cryptoMemcpyROSpec`, `cryptoMemmoveSpec`); `malloc`, `calloc`, `free`, `__errno_location` (bundle `Libc_Malloc`); `pthread_once` on the library's own once object with the routine `thread_local_init` and its effect (`onceHookSpec`); `pthread_key_create` drawing on the capacity for one more key, `T.keyFree` (`keyCreateFreeSpec`, bundle `Libc_PthreadKeys`); `pthread_getspecific`, `pthread_setspecific`, `pthread_mutex_lock`, `pthread_mutex_unlock` (bundle `Libc_Pthread`);
--   - when `env.reliable` is true, as here, `ReliableHooks`: `malloc` and `calloc` also meet the no-fail contracts `mallocNoFailSpec`, `callocNoFailSpec` (a nonzero size, for `calloc` a nonzero product below $2^{64}$, never gives `NULL`), and `pthread_key_create`, `pthread_setspecific`, `pthread_mutex_lock` the contracts `keyCreateFreeNoFailSpec`, `setSpecificNoFailSpec`, `mutexLockNoFailSpec` (they return 0).
--
--   `LibcWorks env externs` says the C library can succeed where it may fail (`HookCanSucceed`: from some running state at the hook's entry, with an aligned stack pointer, meeting the hook's precondition next to the library's load image `bssInit`, the hook returns normally, not out of memory): `malloc(n)` and `calloc(1, n)` return a non-`NULL` block for every $1 \le n \le 65536$; `pthread_key_create` returns 0 (from a state holding `T.keyFree`); `pthread_setspecific` sets a key's value from `NULL` to a nonzero value and returns 0; `pthread_mutex_lock` returns 0. The state from which each call succeeds is the witness's choice: `LibcWorks` shows that the hypotheses do not force a C-library call to fail, not that the witness's C library succeeds from the states the library's code reaches.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), the hypotheses of every contract of the mission hold together

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.nonVacuous_v2 :
    NonVacuous := by
  sorry
