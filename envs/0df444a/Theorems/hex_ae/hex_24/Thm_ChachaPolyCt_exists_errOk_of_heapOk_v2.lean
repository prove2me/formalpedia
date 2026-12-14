-- Prove2me | Theorems.hex_ae.hex_24.Thm_ChachaPolyCt_exists_errOk_of_heapOk_v2
-- name    : ChachaPolyCt.exists_errOk_of_heapOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:02.339921+00:00
-- url     : https://prove2.me/theorems/ae243d28-ab52-5632-b749-fe669fe32675
-- title:
--   err.h, ERR_put_error, ERR_get_error and ERR_clear_error — run in constant time over a representation of the queue
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and every allocator representation `HInv` with `HeapOk_v2 (kernelProgram k) HInv`, there is a representation `EInv` of BoringSSL's per-thread error queue such that `ErrOk (kernelProgram k) HInv EInv` (bundle `ChachaPolyCt_ErrQ`). `EInv env O Q s` reads: the queue owns the allocator blocks `O` and holds the packed codes `Q`, oldest first.
--
--   `ERR_put_error`, `ERR_get_error` and `ERR_clear_error` meet constant-time contracts (`CtCallOut`) over `HInv` and `EInv`: with the arguments and the queue public, `put` appends the packed code (dropping the oldest beyond 15), `get` returns the oldest code (0 if empty) and removes it, `clear` empties the queue. The first call on a queue that owns no blocks may allocate its state (two small blocks, within the credits `errFirstPhys`, `errFirstCount`, `errFirstBytes`, which only such a call asks); the blocks it allocated and the queue's new contents are the call's public output. `put` of the `errno` path (`ERR_LIB_SYS` with reason 0) is excluded; no call site in the executable makes it. The bundle note `ChachaPolyCt_ErrQ` gives the details.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
--
--   It replaces `ChachaPolyCt.exists_errOk_of_heapOk` (6c519315). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/err/err.cc (ERR_put_error, ERR_get_error, ERR_clear_error) and crypto/thread_pthread.cc (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ

open ChachaPolyCt

theorem ChachaPolyCt.exists_errOk_of_heapOk_v2 :
    ∀ k, KernelOk k → ∀ HInv, HeapOk_v2 (kernelProgram k) HInv → ∃ EInv, ErrOk (kernelProgram k) HInv EInv := by
  sorry
