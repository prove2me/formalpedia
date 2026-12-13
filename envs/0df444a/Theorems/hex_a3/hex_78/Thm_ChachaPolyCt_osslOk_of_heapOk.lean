-- Prove2me | Theorems.hex_a3.hex_78.Thm_ChachaPolyCt_osslOk_of_heapOk
-- name    : ChachaPolyCt.osslOk_of_heapOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:32:08.804501+00:00
-- url     : https://prove2.me/theorems/a378f210-2552-50bd-a920-ceab7b409ad0
-- title:
--   mem.h, OPENSSL_malloc and OPENSSL_free — run in constant time; OPENSSL_free leaves the freed block public
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and every allocator representation `HInv` with `HeapOk (kernelProgram k) HInv`, `OsslOk (kernelProgram k) HInv` holds (bundle `ChachaPolyCt_Ossl`), three constant-time contracts (`CtCall`) with the weak allocator hooks absent (their GOT words zero):
--   - `OPENSSL_malloc(req)`, within the credits of `malloc(req + 8)`: returns `u` such that `(u - 8, req + 8)` is a fresh allocator block whose first 8 bytes hold `req`;
--   - `OPENSSL_free(NULL)` changes nothing;
--   - `OPENSSL_free(u)` of such a block (its 8-byte prefix public, its other bytes possibly secret): releases the block and refunds its credits, and the block's bytes are no longer secret.
--
--   The contract states that the freed bytes become public, not that they are zero: the code wipes the block before freeing it, and the allocator may then write freed memory. Allocation failure (a NULL return) is outside the contract, since the precondition supplies the credits.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (OPENSSL_malloc, OPENSSL_free)

import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl

open ChachaPolyCt

theorem ChachaPolyCt.osslOk_of_heapOk :
    ∀ k, KernelOk k → ∀ HInv, HeapOk (kernelProgram k) HInv → OsslOk (kernelProgram k) HInv := by
  sorry
