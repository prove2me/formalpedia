-- Prove2me | Theorems.hex_59.hex_98.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_decrypt_ctr32
-- name    : AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_decrypt_ctr32
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T01:17:47.764781+00:00
-- url     : https://prove2.me/theorems/599844d3-39ba-5a6c-883f-c86a42a204c9
-- title:
--   CRYPTO_gcm128_decrypt_ctr32 is constant-time at a call (Debian OpenSSL 3.5.9, AArch64)
-- statement:
--   The exported C function `CRYPTO_gcm128_decrypt_ctr32(ctx, in, out, len, stream)` of `opensslDebianAesGcmCtLib` (Debian's unmodified AArch64 objects of OpenSSL 3.5.9) is constant-time at a call: `ctPublicCallOk "CRYPTO_gcm128_decrypt_ctr32" 5` with precondition `gcmCryptPre true 304`, public-data relation `gcmCryptPub` and post-condition `gcmCryptPost 304` (bundles `AesGcmDebianCt_Spec` and `AesGcmDebianCt_Calls`).
--
--   Under every placement and hook table with `EnvOk`: take two states at the entry of the function, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same 5 argument registers. Suppose each memory satisfies the precondition for its own ghost value, separately from a frame and the library's data objects in their initial state, and the ghost values are related by the public-data relation. If the two runs from any two return states meeting the post-condition are observationally equivalent, so are the two runs from the entry states (for any two stopping conditions that agree on states with equal program counter, stack pointer and status).
--
--   This is one of the nine conjuncts of `AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_api`, stated on its own so that it can be proved on its own.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, CRYPTO_gcm128_decrypt_ctr32 of crypto/modes/gcm128.c (include/openssl/modes.h), as Debian compiles it, is constant-time

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_CRYPTO_gcm128_decrypt_ctr32 :
    ctPublicCallOk "CRYPTO_gcm128_decrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) := by
  sorry

end AesGcmDebianCt
