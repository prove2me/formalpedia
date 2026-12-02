-- Prove2me | Theorems.hex_69.hex_2c.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_dec_192_kernel
-- name    : AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:14:21.078167+00:00
-- url     : https://prove2.me/theorems/692cdcfa-3671-5a7c-ba4b-71cc2fb46247
-- title:
--   aes_platform.h, unroll8_eor3_aes_gcm_dec_192_kernel — decrypts whole blocks in counter mode under AES-192, continues GHASH over the ciphertext, and returns the byte count
-- statement:
--   Total correctness of the exported function `unroll8_eor3_aes_gcm_dec_192_kernel(in, bitlen, out, Xi, ivec, key)` (`x0`–`x5`) in Debian's AArch64 object code of OpenSSL's `aes-gcm-armv8-unroll8_64.pl`, under the contract `kernelSpecF 80 24 false`, `publicOk` (bundle `AesGcmDebianAll_Spec`; [the companion mission](https://prove2.me/missions/Debian%20OpenSSL%27s%20AArch64%20AES-GCM%3A%20the%20provider%27s%20seal%20and%20open%20compute%20SP%20800-38D%27s%20GCM-AE%20and%20GCM-AD)'s `kernelSpecNoWrap 24 false` with the frame as a parameter): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting FP, Advanced SIMD, AES, PMULL and SHA3 (`ReqAesPmullSha3`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing. Ghost $(io, roK, roH, key, ks, x, o, xi, H, ivb)$, with `BulkOk 24`.
--   - **Before:** `KeySchedOk key ks` with $|key| = 24$, $ks$ at `key` (owned or read-only); the input $x$ at `in`, with `NoSignedWrap in |x|` (the address `in` read as a signed 64-bit integer, plus $|x|$, is at most $2^{63}$), a whole number of 16-byte blocks, $|x| \le 2^{36}$, and as many bytes $o$ at `out`, in place or in separate buffers with $x$ owned or read-only; `bitlen` $= 8|x|$; the 16-byte accumulator $xi$ owned at `Xi`; `htable H` at `Xi + 32` (owned or read-only; the 16 bytes between are not touched); the 16-byte counter block $ivb$ owned at `ivec`; an 80-byte stack frame.
--   - **After:** `x0` $= |x|$; $y = \mathrm{GCTR}_K(ivb, x)$ at `out`; at `Xi` the bytes `ghashFrom H xi x` (GHASH continued over the ciphertext $x$, the input); at `ivec` the block $\mathrm{inc}_{32}^{|x|/16}(ivb)$; the key schedule, the table and (in separate buffers) $x$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/crypto/aes_platform.h lines 127–128 and crypto/modes/asm/aes-gcm-armv8-unroll8_64.pl lines 18–20 (unroll8_eor3_aes_gcm_dec_192_kernel)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_unroll8_eor3_aes_gcm_dec_192_kernel :
    publicOk "unroll8_eor3_aes_gcm_dec_192_kernel" (onCpu ReqAesPmullSha3 (kernelSpecF 80 24 false)) := by
  sorry

end AesGcmDebianAll
