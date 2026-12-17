-- Prove2me | Theorems.hex_7a.hex_d5.Thm_ChachaPolyCt_exists_heapOk_v2
-- name    : ChachaPolyCt.exists_heapOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:23:39.352787+00:00
-- url     : https://prove2.me/theorems/7ad53785-b6ce-5c90-9b31-a96bcbb72513
-- title:
--   musl mallocng — malloc, calloc, realloc and free run in constant time over a representation of the heap
-- statement:
--   For every deterministic kernel `k` (`KernelOk`, bundle `ChachaPolyCt_Calls`) there is a representation `HInv` of musl 1.2.5's allocator such that `HeapOk_v2 (kernelProgram k) HInv` (bundle `ChachaPolyCt_Heap`): `HInv` holds at the start (`HeapInit`, with physical memory and an address-space account for its credits and reserve), survives other code's work between calls (`HeapFrame`) and giving up credits, keeps the live blocks below $2^{48}$, disjoint from each other, from other code's memory and from the executable's static image, and read-write, and `malloc`, `calloc`, `realloc`, `free` and `free(NULL)` meet constant-time contracts (`CtCall`) over it.
--
--   Each call's precondition asks the representation with enough credits for its request, the argument registers and return address public (and a return site of the call: one of `returnSites`, with `sp` 16-byte aligned), secrets only in live blocks or in other code's memory (never in a block being freed or reallocated), and enough writable stack. Its postcondition gives the new list of live blocks (a fresh 16-byte aligned block below $2^{48}$ for `malloc`, `calloc` (zeroed) and `realloc` (holding the old contents)), spends or refunds the credits, changes memory only in the allocator's own memory, the stack below the entry `sp`, `errno` and the released block, and keeps permissions in other code's memory and in the remaining live blocks. The bundle note `ChachaPolyCt_Heap` gives the details.
--
--   It replaces `ChachaPolyCt.exists_heapOk` (f027d288). The allocator contract that statement states (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/malloc/mallocng (malloc, calloc, realloc, free) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2

open ChachaPolyCt

theorem ChachaPolyCt.exists_heapOk_v2 :
    ∀ k, KernelOk k → ∃ HInv, HeapOk_v2 (kernelProgram k) HInv := by
  sorry
