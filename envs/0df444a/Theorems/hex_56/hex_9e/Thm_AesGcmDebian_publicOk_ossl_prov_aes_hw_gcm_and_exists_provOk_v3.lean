-- Prove2me | Theorems.hex_56.hex_9e.Thm_AesGcmDebian_publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v3
-- name    : AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T12:04:07.967724+00:00
-- url     : https://prove2.me/theorems/569e16cf-1568-4952-85e5-7d184c0928f6
-- title:
--   ossl_prov_aes_hw_gcm selects armv8_aes_gcm on AES and PMULL; with UNROLL8_EOR3 its six functions compute SP 800-38D's GCM encryption, tag and (streaming) decryption
-- statement:
--   Two facts about Debian's AArch64 object code of OpenSSL's provider (bundles `AesGcmDebian_Spec`, `AesGcmDebian_InitkeyNonNull` and `AesGcmDebian_InputNoWrap`), for every placement `pl` of `opensslDebianAesGcmLib` and every hook table with `EnvOk`:
--   1. `ossl_prov_aes_hw_gcm(keybits)`, under `hwGcmSpec`, `publicOk`: with the capability word $cap$ of `OPENSSL_armcap_P` readable, it returns in `x0` the address of the table `armv8_aes_gcm` when bits 2 (`ARMV8_AES`) and 5 (`ARMV8_PMULL`) of $cap$ are set, and otherwise that of the generic table `aes_gcm`, 48 bytes further, using no stack.
--   2. There is a representation `PRep : ProvRep` of the engine of `PROV_AES_GCM_CTX` (bytes 248–959) with `ProvOkNoWrap PRep`: the six functions of that table meet their contracts over `PRep`. States are $\langle key, iv, A, ct \rangle$ as in the `gcm128` milestone; $C$ is $ct$ or the empty string; $T$ is `tagBlock key iv A C`, SP 800-38D's $\mathrm{GCTR}_K(J_0, S)$. Each function returns with the stack pointer and the callee-saved registers restored and its frame untouched; inputs may be owned or read-only.
--      - `armv8_aes_gcm_initkey(ctx, key, keylen)` (`internalOk`, frame 4176), with `key` and $ctx + 704$ nonzero (`provInitkeyNonNullSpec`): from the 88 parameter bytes and 712 engine bytes, `keylen` $\in \{16, 24, 32\}$ key bytes and `CapOk`, it returns 1, sets `key_set`, and the engine represents `GcmAbs.keyed key`.
--      - `ossl_gcm_setiv(ctx, iv, ivlen)` (frame 96): any represented state, $8\,ivlen < 2^{64}$; returns 1, the engine represents $\langle key, iv, [\,], - \rangle$.
--      - `ossl_gcm_aad_update(ctx, aad, aad_len)` (frame 80): from $\langle key, iv, A, - \rangle$, $|A| + |a| \le 2^{61}$; returns 1 and represents $\langle key, iv, A \mathbin{+\!\!+} a, - \rangle$.
--      - `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`internalOk`, frame 368): from $\langle key, iv, A, ct \rangle$ and `len` bytes $x$ at `in` with `NoSignedWrap in len`, $|C| + len \le 2^{36} - 32$, `CapOk` (`provUpdateSpecNoWrap`); returns 1, writes `ctrBytes key iv |C| x` to `out`, and represents $\langle key, iv, A, C \mathbin{+\!\!+} c \rangle$ ($c$ the output when the `enc` bit is set, $x$ otherwise).
--      - `ossl_gcm_cipher_final(ctx, tag)` (frame 4256), with a nonzero `tag`: when encrypting, returns 1, writes the 16 bytes of $T$ to `tag` and sets `taglen` to 16; when decrypting, with `taglen` $\le 16$ bytes at `tag`, returns 1 if they are the first `taglen` bytes of $T$ and 0 otherwise. The engine then represents `GcmAbs.keyed key`.
--      - `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` (frame 4320), with the context's `hw` pointing at `armv8_aes_gcm`: from $\langle key, iv, A, - \rangle$, $|A| + |a| \le 2^{61}$, $|x| \le 2^{36} - 32$ with `NoSignedWrap in |x|` (`provOneShotSpecNoWrap`), a 16-byte tag buffer at a nonzero `tag` and `CapOk`; writes `ctrBytes key iv 0 x`, sets `taglen` to 16, and returns 1 with the tag of $A \mathbin{+\!\!+} a$ and the ciphertext written (encrypting), or 1 or 0 as that tag equals the 16 bytes at `tag` (decrypting); the engine then represents `GcmAbs.keyed key`.
--
--   In a run of initkey, setiv, aad-updates and updates, the engine's state records the whole AAD and the whole ciphertext, each update writes the key stream of SP 800-38D's $\mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), \cdot)$ at its offset XORed with its input, and final returns or checks the tag of the whole AAD and ciphertext: the code's account of GCM-AE and GCM-AD (Algorithms 4 and 5).
--
--   The source: `cipher_aes_gcm_hw_armv8.inc`, lines 96–108: “static const PROV_GCM_HW armv8_aes_gcm = { armv8_aes_gcm_initkey, ossl_gcm_setiv, ossl_gcm_aad_update, generic_aes_gcm_cipher_update, ossl_gcm_cipher_final, ossl_gcm_one_shot };”, “const PROV_GCM_HW *ossl_prov_aes_hw_gcm(size_t keybits) { return AES_PMULL_CAPABLE ? &armv8_aes_gcm : &aes_gcm; }”.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 78–108 (the table armv8_aes_gcm and ossl_prov_aes_hw_gcm), cipher_aes_gcm_hw.c and ciphercommon_gcm_hw.c, against M. Dworkin, Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode (GCM) and GMAC, NIST SP 800-38D, November 2007 (https://doi.org/10.6028/NIST.SP.800-38D), Algorithms 4 and 5

import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap

namespace AesGcmDebian

theorem publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v3 :
    publicOk "ossl_prov_aes_hw_gcm" hwGcmSpec ∧ ∃ PRep : ProvRep, ProvOkNoWrap PRep := by
  sorry

end AesGcmDebian
