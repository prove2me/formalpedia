-- Prove2me | Theorems.hex_81.hex_e9.Thm_ChachaPolyCt_osslOk_of_heapOk_v2
-- name    : ChachaPolyCt.osslOk_of_heapOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:23:48.35103+00:00
-- url     : https://prove2.me/theorems/81e9af68-8c84-539e-b5ef-0831eb800362
-- title:
--   mem.h, OPENSSL_malloc and OPENSSL_free — run in constant time; OPENSSL_free leaves the freed block public
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and every allocator representation `HInv` with `HeapOk_v2 (kernelProgram k) HInv`, `OsslOk (kernelProgram k) HInv` holds (bundle `ChachaPolyCt_Ossl`), three constant-time contracts (`CtCall`) with the weak allocator hooks absent (their GOT words zero):
--   - `OPENSSL_malloc(req)`, within the credits of `malloc(req + 8)`: returns `u` such that `(u - 8, req + 8)` is a fresh allocator block whose first 8 bytes hold `req`;
--   - `OPENSSL_free(NULL)` changes nothing;
--   - `OPENSSL_free(u)` of such a block (its 8-byte prefix public, its other bytes possibly secret): releases the block and refunds its credits, and the block's bytes are no longer secret.
--
--   The contract states that the freed bytes become public, not that they are zero: the code wipes the block before freeing it, and the allocator may then write freed memory. Allocation failure (a NULL return) is outside the contract, since the precondition supplies the credits.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
--
--   It replaces `ChachaPolyCt.osslOk_of_heapOk` (a378f210). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (OPENSSL_malloc, OPENSSL_free) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl

open ChachaPolyCt

theorem ChachaPolyCt.osslOk_of_heapOk_v2 :
    ∀ k, KernelOk k → ∀ HInv, HeapOk_v2 (kernelProgram k) HInv → OsslOk (kernelProgram k) HInv := by
  sorry
