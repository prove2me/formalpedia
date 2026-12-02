-- Prove2me | Theorems.hex_c3.hex_7c.Thm_AesGcmDebianAll_publicOk_aes_gcm_dec_128_kernel
-- name    : AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:16:58.346069+00:00
-- url     : https://prove2.me/theorems/c37c039e-485e-50b3-a3ca-75b0b7bf8633
-- title:
--   aes-gcm-armv8_64.pl, aes_gcm_dec_128_kernel — decrypts whole blocks in counter mode under AES-128, continues GHASH over the ciphertext, and returns the byte count
-- statement:
--   Total correctness of the exported function `aes_gcm_dec_128_kernel(in, bitlen, out, Xi, ivec, key)` (`x0`–`x5`) in Debian's AArch64 object code of OpenSSL's `aes-gcm-armv8_64.pl`, under the contract `kernelSpecF 112 16 false`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting FP, Advanced SIMD, AES and PMULL (`ReqAesPmull`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing. Ghost $(io, roK, roH, key, ks, x, o, xi, H, ivb)$, with `BulkOk 16`.
--   - **Before:** `KeySchedOk key ks` with $|key| = 16$, $ks$ at `key` (owned or read-only); the input $x$ at `in`, with `NoSignedWrap in |x|` (the address `in` read as a signed 64-bit integer, plus $|x|$, is at most $2^{63}$), a whole number of 16-byte blocks, $|x| \le 2^{36}$, and as many bytes $o$ at `out`, in place or in separate buffers with $x$ owned or read-only; `bitlen` $= 8|x|$; the 16-byte accumulator $xi$ owned at `Xi`; `htable H` at `Xi + 32` (owned or read-only; the 16 bytes between are not touched); the 16-byte counter block $ivb$ owned at `ivec`; a 112-byte stack frame.
--   - **After:** `x0` $= |x|$; $y = \mathrm{GCTR}_K(ivb, x)$ at `out`; at `Xi` the bytes `ghashFrom H xi x` (GHASH continued over the ciphertext $x$ (its input)); at `ivec` the block $\mathrm{inc}_{32}^{|x|/16}(ivb)$; the key schedule, the table and (in separate buffers) $x$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/aes-gcm-armv8_64.pl (aes_gcm_dec_128_kernel)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_aes_gcm_dec_128_kernel :
    publicOk "aes_gcm_dec_128_kernel" (onCpu ReqAesPmull (kernelSpecF 112 16 false)) := by
  sorry

end AesGcmDebianAll
