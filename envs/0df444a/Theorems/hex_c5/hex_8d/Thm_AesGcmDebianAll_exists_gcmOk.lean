-- Prove2me | Theorems.hex_c5.hex_8d.Thm_AesGcmDebianAll_exists_gcmOk
-- name    : AesGcmDebianAll.exists_gcmOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:23:47.565598+00:00
-- url     : https://prove2.me/theorems/c58d35f4-2fa3-5069-8d42-4d16b8e3cbe0
-- title:
--   gcm128.c, the CRYPTO_gcm128 streaming API — its nine exported functions compute SP 800-38D's GCM for every AES and GHASH implementation, over one representation of the context
-- statement:
--   There is a representation `Rep : GcmRep` of `GCM128_CONTEXT` with `GcmOk Rep` (bundle `AesGcmDebianAll_Spec`): `MresOk Rep`, `ViewStep Rep`, and the total correctness, under sixteen contracts, each `publicOk` on the semantics with CPU features (`Arm64.V2.isa`) for every CPU, every placement `pl` of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, with every byte the precondition owns or reads below $2^{48}$, of nine exported functions of Debian's AArch64 object code of OpenSSL's `gcm128.c`. A context is keyed for a configuration `cfg : GcmCfg`: its AES implementation (`.v8`, the ARMv8 code `aes_v8_encrypt` with the key schedule of `KeySchedOk`, or `.c`, the C code `AES_encrypt` with that of `KeySchedOkC`; `KeyOk`) and its GHASH implementation (`pmull`: the `PMULL` functions `gcm_*_v8`, or the 4-bit table functions `gcm_*_4bit`). Every contract but `_init` and the three refusals asks that the CPU run the configuration (`CfgCpu`: FP and Advanced SIMD, AES for `.v8`, PMULL for `pmull`). States are `GcmAbs` values $\langle key, iv, A, ct \rangle$; $C$ is $ct$ or the empty string; "the context represents $st$ for `cfg`" means some 448 bytes at `ctx`, with the `AES_KEY` at `kp`, satisfy `Rep cfg pl ctx kp · st`. Each function returns with the stack pointer and the callee-saved registers restored and the frame untouched.
--   - `CRYPTO_gcm128_init(ctx, key, block)`, `gcmInitSpec 4144`: from 448 owned bytes, an `AES_KEY` of `key` in the format of an implementation `impl`, `block` the block function of `impl` (`blockFn`), the capability word $cap$ readable with `CapSound cpu cap`, and the CPU running $\langle impl, \text{bit 5 of } cap \rangle$, the context represents `GcmAbs.keyed key` for that configuration.
--   - `_setiv(ctx, iv, len)`, `gcmSetivSpec 160`: from any represented state, the key schedule of its key at `kp`, and `len` bytes $iv$ with $8\,len < 2^{64}$, it represents $\langle key, iv, [\,], - \rangle$.
--   - `_aad(ctx, aad, len)`, `gcmAadSpec 64`: from $\langle key, iv, A, - \rangle$ and bytes $a$ with $|A| + |a| \le 2^{61}$, it returns 0 and represents $\langle key, iv, A \mathbin{+\!\!+} a, - \rangle$.
--   - `_encrypt`, `_decrypt(ctx, in, out, len)` (frames 256, 224) and `_encrypt_ctr32`, `_decrypt_ctr32(ctx, in, out, len, stream)` (frames 1888, 1888), `gcmCryptSpec`, `stream` a CTR function the CPU runs for the context's AES implementation (`CtrFnOk`: `aes_v8_ctr32_encrypt_blocks`, or its `_unroll12_eor3` form on a CPU with SHA3, for `.v8`; `ossl_bsaes_ctr32_encrypt_blocks` for `.c`): from $\langle key, iv, A, ct \rangle$ with the key schedule at `kp`, `len` bytes $x$ at `in` and $|C| + len \le 2^{36} - 32$, it returns 0, writes $y = $ `ctrBytes key iv |C| x` to `out`, and represents $\langle key, iv, A, C \mathbin{+\!\!+} c \rangle$ with $c = y$ when encrypting and $c = x$ when decrypting; for the configuration `bulkCfg` (ARMv8 AES, `PMULL` GHASH), when $|C \mathbin{+\!\!+} c|$ is a multiple of 16 the bytes also satisfy `GcmView`.
--   - `_finish(ctx, tag, len)`, `gcmFinishSpec 4176`: with $len \le 16$ bytes $t$ at a nonzero `tag` (owned or read-only), it returns 0 in `w0` exactly when $t$ is the first $len$ bytes of `tagBlock key iv A C`, and represents `GcmAbs.keyed key`.
--   - `_tag(ctx, tag, len)`, `gcmTagSpec 4224`: it writes the first $\min(len, 16)$ bytes of `tagBlock key iv A C` to `tag` and represents `GcmAbs.keyed key`.
--   - The refusals: `_aad` after message bytes returns $-2$ and past the AAD limit $-1$, context bytes unchanged; each encryption and decryption call past the message limit returns $-1$, context bytes unchanged, reading neither buffer; `_finish` with a null `tag` or $len > 16$ returns $-1$ and represents `GcmAbs.keyed key`.
--   - `MresOk Rep`: in every represented state with an IV, `mres` (offset 376) is congruent to $|C|$ modulo 16. `ViewStep Rep`: a `bulkCfg` context in `GcmView` stays represented, for a longer message also a multiple of 16 bytes, when only `Yi`, the message length and `Xi` change to the `GcmView` of that message.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/openssl/modes.h lines 117–136 and crypto/modes/gcm128.c (CRYPTO_gcm128_init, _setiv, _aad, _encrypt, _decrypt, _encrypt_ctr32, _decrypt_ctr32, _finish, _tag)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem exists_gcmOk :
    ∃ Rep : GcmRep, GcmOk Rep := by
  sorry

end AesGcmDebianAll
