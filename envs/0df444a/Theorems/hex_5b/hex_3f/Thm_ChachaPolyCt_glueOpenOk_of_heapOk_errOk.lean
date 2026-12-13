-- Prove2me | Theorems.hex_5b.hex_3f.Thm_ChachaPolyCt_glueOpenOk_of_heapOk_errOk
-- name    : ChachaPolyCt.glueOpenOk_of_heapOk_errOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:36:21.997418+00:00
-- url     : https://prove2.me/theorems/5b3fcfbc-30df-5610-9e1a-a4577fbf78de
-- title:
--   e_chacha20poly1305.cc, the open methods — run in constant time and return whether the tag verifies
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) and all representations `HInv`, `EInv` with `HeapOk (kernelProgram k) HInv` and `ErrOk (kernelProgram k) HInv EInv`, `GlueOpenOk (kernelProgram k) HInv EInv` (bundle `ChachaPolyCt_Glue`): `aead_chacha20_poly1305_openv_detached` and `aead_xchacha20_poly1305_openv_detached` meet constant-time contracts (`CtCallOut`) with the public API's precondition and postcondition (`ApiPre`, `ApiPost`) and `GluePre`, when the verdict `glueOpenOk` of the bytes in memory is the public `ok`: the script language's `detachedOk` on the context the object holds (the AEAD, the key at offset 8, the tag length at offset 568), the nonce, the AD chunks and the inputs concatenated, and the tag. `x7` is ignored and may hold secrets.
--
--   Each returns `ok`; the context object is unchanged; the outputs (plaintext) are secret afterwards and their value is not stated.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc (chacha20_poly1305_openv_detached and the open methods of both AEADs)

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue

open ChachaPolyCt

theorem ChachaPolyCt.glueOpenOk_of_heapOk_errOk :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      GlueOpenOk (kernelProgram k) HInv EInv := by
  sorry
