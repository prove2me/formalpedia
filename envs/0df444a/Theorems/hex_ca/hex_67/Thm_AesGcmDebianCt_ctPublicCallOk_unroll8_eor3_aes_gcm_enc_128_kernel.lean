-- Prove2me | Theorems.hex_ca.hex_67.Thm_AesGcmDebianCt_ctPublicCallOk_unroll8_eor3_aes_gcm_enc_128_kernel
-- name    : AesGcmDebianCt.ctPublicCallOk_unroll8_eor3_aes_gcm_enc_128_kernel
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:55:42.868477+00:00
-- url     : https://prove2.me/theorems/ca6778f4-1f07-49fa-8550-7708e9d27516
-- title:
--   aes-gcm-armv8-unroll8_64.pl, unroll8_eor3_aes_gcm_enc_128_kernel — constant time in the data, Xi, the counter, the table and the round keys (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `unroll8_eor3_aes_gcm_enc_128_kernel(in, bitlen, out, Xi, ivec, key)` (`x0`–`x5`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 objects of OpenSSL 3.5.9, unmodified), the fused AES-128-CTR encryption and GHASH kernel, is constant-time at a call: `ctPublicCallOk "unroll8_eor3_aes_gcm_enc_128_kernel" 6 kernelPre kernelPub kernelPost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x5`, so the same pointers and the same `bitlen`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `kernelPre` for its own ghost value $(io, roK, roH, ks, x, o, xi, ht, ivb)$: the input $x$ at `in` (whole 16-byte blocks, at most $2^{36}$ bytes, not crossing $2^{63}$ with its start read as a signed number, `NoSignedWrap`) and as many bytes $o$ at `out` (in place when $io$ is `none`, otherwise separate buffers), `bitlen` $= 8|x|$, the 16 owned bytes $xi$ at `Xi`, 192 bytes $ht$ at `Xi + 32` (owned or read-only, by $roH$), the 16 owned bytes $ivb$ at `ivec`, 244 bytes $ks$ at `key` (by $roK$), and an 80-byte stack frame (`bulkMem`). Suppose the two ghost values agree on $io$, $roK$ and $roH$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `kernelPost`: `|x|` bytes written at `out` (at `in` in place), the input unchanged, 16 bytes written at `Xi`, the table at `Xi + 32` unchanged, 16 bytes written at `ivec`, the key bytes unchanged, and the 80-byte stack frame (`kernelRet`, with `bulkBack`), in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the data, `Xi`, the table, the counter block (including a 32-bit counter that wraps) and the round keys. The input may be empty.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), include/crypto/aes_platform.h lines 127-128 and crypto/modes/asm/aes-gcm-armv8-unroll8_64.pl lines 19-20 (unroll8_eor3_aes_gcm_enc_128_kernel)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_unroll8_eor3_aes_gcm_enc_128_kernel :
    ctPublicCallOk "unroll8_eor3_aes_gcm_enc_128_kernel" 6 kernelPre kernelPub kernelPost := by
  sorry

end AesGcmDebianCt
