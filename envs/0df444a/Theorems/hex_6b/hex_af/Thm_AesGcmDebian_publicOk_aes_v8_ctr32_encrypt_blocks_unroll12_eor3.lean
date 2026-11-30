-- Prove2me | Theorems.hex_6b.hex_af.Thm_AesGcmDebian_publicOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3
-- name    : AesGcmDebian.publicOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T17:09:31.227798+00:00
-- url     : https://prove2.me/theorems/6bafe2b7-d527-5ed3-b6fb-2aeb0894922e
-- title:
--   SP 800-38D §6.5 — aes_v8_ctr32_encrypt_blocks_unroll12_eor3 computes GCTR over whole blocks
-- statement:
--   Total correctness of the exported function `aes_v8_ctr32_encrypt_blocks_unroll12_eor3(in, out, blocks, key, ivec)` (`x0`–`x4`) in Debian's AArch64 object code of OpenSSL's `aesv8-armx.pl`, under the contract `ctr32Spec 192`, `publicOk` (bundle `AesGcmDebian_Spec`): for every placement of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. Ghost $(io, roK, roV, key, ks, x, o, ivb)$.
--   - **Before:** `KeySchedOk key ks` with $ks$ at `key`; the 16-byte counter block $ivb$ at `ivec` (each owned or read-only); $1 \le$ `blocks`; the $16 \cdot$`blocks` bytes $x$ at `in` and as many bytes $o$ at `out`, in place or in separate buffers, with $|x| \le 2^{36}$; a 192-byte stack frame.
--   - **After:** $\mathrm{GCTR}_K(ivb, x)$ (`gctr key (blockOfBytes ivb) x`, SP 800-38D's Algorithm 3 with AES under `key`) at `out`; $ivb$, $ks$ and the frame handed back, $ivb$ unchanged.
-- source:
--   M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), §6.5, Algorithm 3 (p. 13), implemented by aes_v8_ctr32_encrypt_blocks_unroll12_eor3 of crypto/aes/asm/aesv8-armx.pl in Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3 :
    publicOk "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" (fun _ => ctr32Spec 192) := by
  sorry

end AesGcmDebian
