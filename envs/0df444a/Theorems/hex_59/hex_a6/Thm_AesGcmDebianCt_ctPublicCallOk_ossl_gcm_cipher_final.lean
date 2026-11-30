-- Prove2me | Theorems.hex_59.hex_a6.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_cipher_final
-- name    : AesGcmDebianCt.ctPublicCallOk_ossl_gcm_cipher_final
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T09:08:10.363697+00:00
-- url     : https://prove2.me/theorems/59a6f192-4ceb-5193-8ffd-eee895589023
-- title:
--   ossl_gcm_cipher_final is constant-time at a call (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `ossl_gcm_cipher_final(ctx, tag)` of Debian's AArch64 `ciphercommon_gcm_hw.o` (OpenSSL 3.5.9), in the library `opensslDebianAesGcmCtLib`, meets the relational call contract `ctPublicCallOk` with 2 argument registers, precondition `provFinalPre`, public relation `provFinalPub` and post-condition `provFinalPost` (bundles `AesGcmDebianCt_Calls` and `AesGcmDebianCt_Spec`). This is exactly the sixth conjunct of the goal `AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2`, published on its own so that the goal's proof can be split.
--
--   `ctPublicCallOk` is `ctCallOk` with the name required to be one of the library's exported symbols. `ctCallOk`: under every placement and hook table with `EnvOk`, take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same first 2 argument registers; every other register, the vector registers and the flags may differ. If the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, the precondition for its own ghost value, and the two ghost values are related by the public relation, then the two runs, followed past the return into whatever code runs next, are observationally equivalent, provided they are so from any two return states (at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet the post-condition.
--
--   Precondition: the 88 parameter bytes, the 712 engine bytes at `ctx + 248` with `EngOk`, a 4256-byte frame and, when encrypting, 16 owned bytes at `tag`; when decrypting with a nonzero `tag` and `taglen` $\le 16$, the `taglen` received tag bytes (read-only or owned, public which). Public: the `enc` bit, `taglen`, `engPubBytes`. Post (nothing about the return value, the verdict when decrypting): 88 parameter bytes with the `enc` bit as at entry and `taglen` 16 when encrypting, unchanged when decrypting; the engine with the same public engine bytes in the two runs; 16 bytes written at `tag` when encrypting and the received tag unchanged when decrypting (`finalTagBack`); the frame.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/ciphercommon_gcm_hw.c (ossl_gcm_cipher_final), a conjunct of AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem ctPublicCallOk_ossl_gcm_cipher_final :
    ctPublicCallOk "ossl_gcm_cipher_final" 2 provFinalPre provFinalPub provFinalPost := by
  sorry

end AesGcmDebianCt
