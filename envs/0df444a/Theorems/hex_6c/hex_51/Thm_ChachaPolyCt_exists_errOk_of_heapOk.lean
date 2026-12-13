-- Prove2me | Theorems.hex_6c.hex_51.Thm_ChachaPolyCt_exists_errOk_of_heapOk
-- name    : ChachaPolyCt.exists_errOk_of_heapOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:36:50.027061+00:00
-- url     : https://prove2.me/theorems/6c519315-9403-5bc5-98fd-b3bf9d0c1c6b
-- title:
--   err.h, ERR_put_error, ERR_get_error and ERR_clear_error — run in constant time over a representation of the queue
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and every allocator representation `HInv` with `HeapOk (kernelProgram k) HInv`, there is a representation `EInv` of BoringSSL's per-thread error queue such that `ErrOk (kernelProgram k) HInv EInv` (bundle `ChachaPolyCt_ErrQ`). `EInv env O Q s` reads: the queue owns the allocator blocks `O` and holds the packed codes `Q`, oldest first.
--
--   `ERR_put_error`, `ERR_get_error` and `ERR_clear_error` meet constant-time contracts (`CtCallOut`) over `HInv` and `EInv`: with the arguments and the queue public, `put` appends the packed code (dropping the oldest beyond 15), `get` returns the oldest code (0 if empty) and removes it, `clear` empties the queue. The first call on a queue that owns no blocks may allocate its state (two small blocks, within the credits `errFirstPhys`, `errFirstCount`, `errFirstBytes`, which only such a call asks); the blocks it allocated and the queue's new contents are the call's public output. `put` of the `errno` path (`ERR_LIB_SYS` with reason 0) is excluded; no call site in the executable makes it. The bundle note `ChachaPolyCt_ErrQ` gives the details.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/err/err.cc (ERR_put_error, ERR_get_error, ERR_clear_error) and crypto/thread_pthread.cc

import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ

open ChachaPolyCt

theorem ChachaPolyCt.exists_errOk_of_heapOk :
    ∀ k, KernelOk k → ∀ HInv, HeapOk (kernelProgram k) HInv → ∃ EInv, ErrOk (kernelProgram k) HInv EInv := by
  sorry
