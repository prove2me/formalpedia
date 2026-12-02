-- Prove2me | Theorems.hex_69.hex_7d.Thm_AesGcmDebianAll_publicOk_ossl_bsaes_ctr32_encrypt_blocks
-- name    : AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:20:07.824631+00:00
-- url     : https://prove2.me/theorems/697db1be-5df2-5dde-834f-080089f50139
-- title:
--   SP 800-38D §6.5 — ossl_bsaes_ctr32_encrypt_blocks, the bit-sliced NEON code, computes GCTR on whole blocks with the C key schedule
-- statement:
--   Total correctness of the exported function `ossl_bsaes_ctr32_encrypt_blocks(in, out, blocks, key, ivec)` (`x0`–`x4`) in Debian's AArch64 object code of OpenSSL's `bsaes-armv8.pl`, under the contract `bsCtrSpec (fun kl => 128 * rounds kl - 16)`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting FP and Advanced SIMD (`BaseCpu`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing. Ghost $(io, roK, roV, key, ks, x, o, ivb)$.
--   - **Before:** `KeySchedOkC key ks` (the key schedule in the layout of `AES_set_encrypt_key`), at `key` (owned or read-only); `blocks` $\ge 1$, the $16 \cdot$ `blocks` bytes $x$ at `in`, $|x| \le 2^{36}$, and as many bytes $o$ at `out`, in place or in separate buffers with $x$ owned or read-only; the 16-byte counter block $ivb$ at `ivec` (owned or read-only); a stack frame of $128\,Nr - 16$ bytes (1264, 1520 and 1776 bytes for 10, 12 and 14 rounds).
--   - **After:** $\mathrm{GCTR}_K(ivb, x)$ at `out` (SP 800-38D's Algorithm 3 with the 32-bit counter increment $\mathrm{inc}_{32}$); $ivb$, $ks$ and (in separate buffers) $x$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/aes/asm/bsaes-armv8.pl lines 1262–1300 (ossl_bsaes_ctr32_encrypt_blocks)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_ossl_bsaes_ctr32_encrypt_blocks :
    publicOk "ossl_bsaes_ctr32_encrypt_blocks"
      (onCpu BaseCpu (bsCtrSpec fun kl => 128 * AesGcmDebian.Fips197.rounds kl - 16)) := by
  sorry

end AesGcmDebianAll
