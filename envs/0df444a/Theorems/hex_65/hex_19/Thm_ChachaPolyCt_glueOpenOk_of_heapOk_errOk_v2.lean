-- Prove2me | Theorems.hex_65.hex_19.Thm_ChachaPolyCt_glueOpenOk_of_heapOk_errOk_v2
-- name    : ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-14T02:24:03.893202+00:00
-- url     : https://prove2.me/theorems/65197414-fbc2-5cc3-9724-02d4ff4be471
-- title:
--   e_chacha20poly1305.cc, the open methods — run in constant time and return whether the tag verifies
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv` with `HeapOk_v2 (kernelProgram k) HInv` and `ErrOk (kernelProgram k) HInv EInv`, `GlueOpenOk (kernelProgram k) HInv EInv` (bundle `ChachaPolyCt_Glue`): `aead_chacha20_poly1305_openv_detached` and `aead_xchacha20_poly1305_openv_detached` meet constant-time contracts (`CtCallOut`) with the public API's precondition and postcondition (`ApiPre`, `ApiPost`) and `GluePre`, when the verdict `glueOpenOk` of the bytes in memory is the public `ok`: the script language's `detachedOk` on the context the object holds (the AEAD, the key at offset 8, the tag length at offset 568), the nonce, the AD chunks and the inputs concatenated, and the tag. `x7` is ignored and may hold secrets.
--
--   Each returns `ok`; the context object is unchanged; the outputs (plaintext) are secret afterwards and their value is not stated.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
--
--   It replaces `ChachaPolyCt.glueOpenOk_of_heapOk_errOk` (5b3fcfbc). The allocator contract that statement assumes (bundle `ChachaPolyCt_Heap`) admits an `auxv` vector and `AT_RANDOM` seed in the executable's writable image memory, which other code may rewrite between allocator calls, so the first allocation can fault and no representation meets `HeapOk` (`ChachaPolyCt.exists_heapOk` is disproved). The second form uses `HeapEnvOk_v2` (bundle `ChachaPolyCt_Heap_v2`), which keeps the vector and the seed off the image.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (chacha20_poly1305_openv_detached and the open methods of both AEADs) (second form of the allocator environment, HeapEnvOk_v2)

import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue

open ChachaPolyCt

theorem ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      GlueOpenOk (kernelProgram k) HInv EInv := by
  sorry
