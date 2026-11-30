-- Prove2me | Theorems.hex_bc.hex_80.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_one_shot
-- name    : AesGcmDebianCt.ctPublicCallOk_ossl_gcm_one_shot
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T09:08:10.511204+00:00
-- url     : https://prove2.me/theorems/bc807d58-98f7-5ae1-8e46-6de0926cada6
-- title:
--   ossl_gcm_one_shot is constant-time at a call, with its failure exits (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` of Debian's AArch64 `ciphercommon_gcm_hw.o` (OpenSSL 3.5.9), in the library `opensslDebianAesGcmCtLib`, meets the relational call contract `ctPublicCallOk` with 8 argument registers, precondition `provOneShotPre`, public relation `provOneShotPub` and post-condition `provOneShotExitsPost` (bundles `AesGcmDebianCt_OneShotExits`, `AesGcmDebianCt_Calls` and `AesGcmDebianCt_Spec`). This is exactly the last conjunct of the goal `AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2`, published on its own so that the goal's proof can be split.
--
--   `ctPublicCallOk` is `ctCallOk` with the name required to be one of the library's exported symbols. `ctCallOk`: under every placement and hook table with `EnvOk`, take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same first 8 argument registers; every other register, the vector registers and the flags may differ. If the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, the precondition for its own ghost value, and the two ghost values are related by the public relation, then the two runs, followed past the return into whatever code runs next, are observationally equivalent, provided they are so from any two return states (at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet the post-condition.
--
--   Precondition: the 88 parameter bytes (`enc` public), `libctx` and `hw` at `ctx + 232` with `hw` the address of the table `armv8_aes_gcm`, the 712 engine bytes at `ctx + 248` with `EngOk`, the AAD (read-only or owned, public which), the data at `in` (at most $2^{36}$ bytes; `NoSignedWrap`) and `out` (buffer mode public), 16 owned bytes at `tag`, the capability word with `CapOk` (public, as its GOT target), a 4320-byte frame; `engPubBytes` public. Post (nothing about the return value, the verdict when decrypting): 88 parameter bytes with the `enc` bit as at entry and either `taglen` 16 or all 88 bytes as at entry (when the AAD or cipher update fails, the function returns before the store `ctx->taglen = GCM_TAG_MAX_SIZE`), `libctx` and `hw` unchanged, the engine with the same public engine bytes in the two runs, the AAD and the input unchanged, `in_len` bytes written at `out` (at `in` in place), 16 at `tag`, the capability word, the frame (`oneShotBackExits`).
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/ciphercommon_gcm_hw.c lines 50-68 (ossl_gcm_one_shot), a conjunct of AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2

import Definitions.hex_36.hex_22.Def_AesGcmDebianCt_OneShotExits

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem ctPublicCallOk_ossl_gcm_one_shot :
    ctPublicCallOk "ossl_gcm_one_shot" 8 provOneShotPre provOneShotPub provOneShotExitsPost := by
  sorry

end AesGcmDebianCt
