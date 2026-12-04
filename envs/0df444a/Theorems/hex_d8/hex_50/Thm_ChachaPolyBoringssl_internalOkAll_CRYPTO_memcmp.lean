-- Prove2me | Theorems.hex_d8.hex_50.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_memcmp
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_memcmp
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T01:51:06.224493+00:00
-- url     : https://prove2.me/theorems/d8506619-f0e3-5971-ac41-cf1801311b45
-- title:
--   mem.h, CRYPTO_memcmp — returns zero iff the two byte strings are equal
-- statement:
--   Total correctness of `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`) under `internalOkAll` with `memcmpSpec` (bundle `ChachaPolyBoringssl_AeadSpec`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition and the stack pointer and callee-saved registers restored. It uses no stack. Ghost: the two byte strings $as$, $bs$.
--   - **Before:** `len` $= |as| = |bs|$, the bytes $as$ at `a` and $bs$ at `b`, each owned or read-only (the two may be the same memory when both are read-only).
--   - **After:** `w0` $= 0$ exactly when $as = bs$; both handed back.
--
--   The value only: the header's timing sentence (“independent of the contents”) is not stated, since the model has values and no time. The function is declared in the public header `include/openssl/mem.h` and kept, not exported, by the static link.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (CRYPTO_memcmp)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.internalOkAll_CRYPTO_memcmp :
    internalOkAll "CRYPTO_memcmp" (fun _ _ => memcmpSpec) := by
  sorry
