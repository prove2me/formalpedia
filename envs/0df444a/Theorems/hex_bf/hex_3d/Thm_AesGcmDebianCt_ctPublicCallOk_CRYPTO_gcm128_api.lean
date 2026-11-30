-- Prove2me | Theorems.hex_bf.hex_3d.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_api
-- name    : AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_api
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T00:04:43.98122+00:00
-- url     : https://prove2.me/theorems/bf3d3d0c-b56a-519b-ac96-83f60162b7a5
-- title:
--   modes.h and gcm128.c, the CRYPTO_gcm128 API — init, setiv, aad, encrypt, decrypt, the ctr32 variants, finish and tag are constant-time (Debian's OpenSSL, AArch64)
-- statement:
--   Nine exported C functions of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified), the `gcm128.c` streaming API, are constant-time at a call, as a conjunction of nine `ctPublicCallOk` statements (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), each under every placement and hook table with `EnvOk`:
--   - `CRYPTO_gcm128_init(ctx, key, block)`, 3 argument registers, with `gcmInitPre`, `gcmInitPub` and `gcmInitPost`;
--   - `CRYPTO_gcm128_setiv(ctx, iv, len)`, 3, with `gcmBytesPre 80`, `gcmBytesPub` and `gcmBytesPost 80`, and `CRYPTO_gcm128_aad(ctx, aad, len)`, 3, with `gcmBytesPre 64`, `gcmBytesPub` and `gcmAadPost`;
--   - `CRYPTO_gcm128_encrypt(ctx, in, out, len)`, 4, with `gcmCryptPre false 176` and `gcmCryptPost 176`, `CRYPTO_gcm128_decrypt`, 4, with `gcmCryptPre false 144` and `gcmCryptPost 144`, `CRYPTO_gcm128_encrypt_ctr32(ctx, in, out, len, stream)` and `_decrypt_ctr32`, 5, with `gcmCryptPre true 304` and `gcmCryptPost 304`, all with `gcmCryptPub`;
--   - `CRYPTO_gcm128_finish(ctx, tag, len)`, 3, with `gcmFinishPre`, `gcmBytesPub` and `gcmFinishPost`;
--   - `CRYPTO_gcm128_tag(ctx, tag, len)`, 3, with `gcmTagPre`, `gcmTagPub` and `gcmTagPost`.
--
--   For each function: take two states at its entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers (as many as listed), so the same pointers and lengths; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, the precondition for its own ghost value, and that the two ghost values are related by the public-data relation. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet the function's post-condition, which gives back in each run, with the library's data objects in their initial state and the caller's frame:
--   - `init`: the 448 context bytes, now with `CtxOk` for the key at `key` and the same public context bytes in the two runs, the key bytes and the capability word unchanged, the frame;
--   - `setiv`, `aad`: the context (`gcmCtx`, the key bytes unchanged) with new bytes meeting `CtxOk` and the same public context bytes in the two runs, the input bytes unchanged, the frame; for `aad` also the same return value in the two runs;
--   - `encrypt`, `decrypt` and the ctr32 variants: the same return value in the two runs; the context with new bytes and the same public context bytes in the two runs; `len` bytes written at `out` (at `in` in place), the input unchanged; the frame;
--   - `finish`: the context with new bytes and the same public context bytes in the two runs; the tag bytes unchanged when `tag` is nonzero and `len` $\le 16$; the frame; nothing about the return value (the verdict);
--   - `tag`: the context with new bytes and the same public context bytes in the two runs; $\min(\text{len}, 16)$ bytes written at `tag`; the frame.
--
--   The preconditions:
--   - `init`: 448 owned bytes at `ctx` (any contents), the 244 `AES_KEY` bytes at `key` with round count 10, 12 or 14, `block` the address of `aes_v8_encrypt`, the capability word readable with `CapOk`, a 4144-byte frame. Public: whether the key is read-only, the round count, the capability word and its GOT target.
--   - The others: the 448 context bytes `cb` owned at `ctx` with `CtxOk pl kp cb` — `funcs.ghash` and `funcs.gmult` the addresses of `gcm_ghash_v8` and `gcm_gmult_v8`, `block` that of `aes_v8_encrypt`, `key` the address `kp`, `mres` $< 48$, `ares` $< 16$ — and the 244 `AES_KEY` bytes at `kp` with round count 10, 12 or 14 (`gcmCtx`). Public (`ctxPub`): `kp`, the context bytes 48–63 and 360–399 (the AAD and message lengths, `funcs.ghash`, `funcs.gmult`, `mres`, `ares`, `block`, `key`), whether the key is read-only, the round count. Secret: every other context byte (`Yi`, `EKi`, `EK0`, `Xi`, `H`, `Htable`, `funcs.ginit`, `Xn`) and the round keys.
--   - `setiv` and `aad`: the `len` bytes at `iv` or `aad`, read-only or owned (public which); frames 80 and 64.
--   - `encrypt`, `decrypt` and the ctr32 variants: the `len` bytes at `in` and at `out` (in place or separate, public which), for the ctr32 variants `stream` the address of `aes_v8_ctr32_encrypt_blocks` or of `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`; frames 176, 144, 304, 304.
--   - `finish`: a 4176-byte frame and, when `tag` is nonzero and `len` $\le 16$, the `len` bytes at `tag`, read-only or owned (public which); the tag bytes, and so the verdict, are secret.
--   - `tag`: $\min(\text{len}, 16)$ owned bytes at `tag`; a 4224-byte frame.
--
--   No functional invariant is assumed: the secret fields may hold anything, and the counters any values in range, whether or not a sequence of API calls could produce them. Calls past the length limits, `aad` after message bytes and `finish` with a null tag or more than 16 tag bytes return their error codes, and are covered as well.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/openssl/modes.h lines 117-136 and crypto/modes/gcm128.c (CRYPTO_gcm128_init, _setiv, _aad, _encrypt, _decrypt, _encrypt_ctr32, _decrypt_ctr32, _finish, _tag)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_CRYPTO_gcm128_api :
    ctPublicCallOk "CRYPTO_gcm128_init" 3 gcmInitPre gcmInitPub gcmInitPost ∧
    ctPublicCallOk "CRYPTO_gcm128_setiv" 3 (gcmBytesPre 80) gcmBytesPub (gcmBytesPost 80) ∧
    ctPublicCallOk "CRYPTO_gcm128_aad" 3 (gcmBytesPre 64) gcmBytesPub gcmAadPost ∧
    ctPublicCallOk "CRYPTO_gcm128_encrypt" 4 (gcmCryptPre false 176) gcmCryptPub
      (gcmCryptPost 176) ∧
    ctPublicCallOk "CRYPTO_gcm128_decrypt" 4 (gcmCryptPre false 144) gcmCryptPub
      (gcmCryptPost 144) ∧
    ctPublicCallOk "CRYPTO_gcm128_encrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) ∧
    ctPublicCallOk "CRYPTO_gcm128_decrypt_ctr32" 5 (gcmCryptPre true 304) gcmCryptPub
      (gcmCryptPost 304) ∧
    ctPublicCallOk "CRYPTO_gcm128_finish" 3 gcmFinishPre gcmBytesPub gcmFinishPost ∧
    ctPublicCallOk "CRYPTO_gcm128_tag" 3 gcmTagPre gcmTagPub gcmTagPost := by
  sorry

end AesGcmDebianCt
