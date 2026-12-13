-- Prove2me | Theorems.hex_6c.hex_f5.Thm_ChachaPolyCt_pthreadOk
-- name    : ChachaPolyCt.pthreadOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:31:11.604377+00:00
-- url     : https://prove2.me/theorems/6cf5d148-256d-5e3e-ba70-57069bd0ded4
-- title:
--   musl threads — the single-threaded pthread_once, key, specific-data and mutex calls BoringSSL makes
-- statement:
--   For every deterministic kernel `k` (`KernelOk`), `PthreadOk (kernelProgram k)` (bundle `ChachaPolyCt_Pthread`): seven leaf contracts (`PlainCall`) for musl 1.2.5's pthread functions as one thread runs them, with every object involved public:
--   - `pthread_once(ctl, fn)` with the control word 2 returns 0 and writes nothing;
--   - the first `pthread_once(&g_thread_local_init_once, thread_local_init)` runs `thread_local_init`, which creates a key with destructor `thread_local_destructor` into `g_thread_local_key` and records success in `g_thread_local_key_created`, then sets the control word to 2 and returns 0;
--   - `pthread_key_create(k, dtor)` takes the first free key from `next_key` on (storing `dtor`, or musl's `nodtor` for null) and returns 0, or returns `EAGAIN` (11) when all 128 keys are taken;
--   - `pthread_getspecific(k)` returns word `k` of the thread's `tsd` array; `pthread_setspecific(k, v)` stores `v` there, sets bit 0 of `tsd_used` if the word changed, and returns 0;
--   - `pthread_mutex_lock` of a free normal mutex sets its lock word to 16, `pthread_mutex_unlock` of a held one without waiters sets it to 0; both return 0. The mutex is 4-byte aligned, and its 40 bytes lie apart from the stack the call may use (`pthread_mutex_unlock` saves registers there before reading the mutex type). Likewise the `pthread_once` control word and the `tsd` pointer and word `pthread_getspecific` reads. Every buffer these calls read ends at or below $2^{64}$ (`PubBytes`, `PubIn`), since the loads do not wrap.
--
--   `thread_local_destructor` itself has no contract: no code in the executable runs key destructors (its symbol table, `source/script.nm.txt`, has neither `pthread_exit` nor musl's `__pthread_tsd_run_dtors`).
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/thread (pthread_once, pthread_key_create, pthread_getspecific, pthread_setspecific, pthread_mutex_lock, pthread_mutex_unlock)

import Definitions.hex_15.hex_15.Def_ChachaPolyCt_Pthread

open ChachaPolyCt

theorem ChachaPolyCt.pthreadOk :
    ∀ k, KernelOk k → PthreadOk (kernelProgram k) := by
  sorry
