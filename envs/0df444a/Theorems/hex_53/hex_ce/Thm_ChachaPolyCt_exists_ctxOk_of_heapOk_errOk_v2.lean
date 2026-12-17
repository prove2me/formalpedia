-- Prove2me | Theorems.hex_53.hex_ce.Thm_ChachaPolyCt_exists_ctxOk_of_heapOk_errOk_v2
-- name    : ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:02.660394+00:00
-- url     : https://prove2.me/theorems/53ce0337-76c2-53b9-a584-733038187d48
-- title:
--   aead.h, the EVP_AEAD API — every public call the driver makes runs in constant time over a context representation
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv` with `HeapOk_v2 (kernelProgram k) HInv` and `ErrOk (kernelProgram k) HInv EInv`, there is a representation `CInv` of `EVP_AEAD_CTX` objects with `CtxOk (kernelProgram k) HInv EInv CInv` (bundle `ChachaPolyCt_Ctx`): `CInv env q c s` reads "the 576-byte object at `q` represents the context `c` of the script language (AEAD, key, tag length, cleared)", it depends only on the object's bytes, and every public AEAD function the driver calls meets a constant-time contract over the three representations.
--
--   The common precondition `ApiPre` asks the representations with credits for the call's requests, the argument registers, stack arguments, result cells and argument arrays public, every buffer below $2^{48}$ in caller memory with the aliasing BoringSSL allows (outputs disjoint from every input except their own, in place at the same start), and enough stack; the key is never public. The common postcondition `ApiPost` gives an AAPCS64 return, memory changed only where the call may write, permissions kept, and both representations kept with the credits of the blocks left to the caller. Functionally: `new`, `init` and `init_with_direction` succeed exactly when the key is 32 bytes and the tag length at most 16, and then represent the key; `zero` clears; `cleanup` keeps the object allocated (nothing is stated about the context afterwards); `free` wipes and releases a block that is not the error queue's; `get_iv` returns 0; each authenticating call (`open`, `open_gather`, `openv`, `openv_detached`) returns the public verdict `ok`, which the precondition ties to the script language's verdict on the bytes in memory; seals bound their output lengths; the seal and open calls leave the object's bytes unchanged, and a successful `open` writes no byte of `out` at or beyond `in_len`. The bundle note `ChachaPolyCt_Ctx` gives the details.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
--
--   It replaces `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk` (c0e67cc3). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h and crypto/fipsmodule/cipher/aead.cc.inc (the public EVP_AEAD API) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx

open ChachaPolyCt

theorem ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      ∃ CInv, CtxOk (kernelProgram k) HInv EInv CInv := by
  sorry
