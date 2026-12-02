-- Prove2me | Theorems.hex_87.hex_e5.Thm_AesGcmDebianAll_gcm_encrypt_ok
-- name    : AesGcmDebianAll.gcm_encrypt_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:57.330389+00:00
-- url     : https://prove2.me/theorems/87e509aa-e260-59e4-9951-ee3f9ccbd7b0
-- title:
--   CRYPTO_gcm128_encrypt encrypts the next piece of a message, for every configuration
-- statement:
--   `CRYPTO_gcm128_encrypt(ctx, in, out, len)` meets `gcmCryptSpec true false 256 gcmRepAll`: from a represented state with key, IV, AAD $A$ and ciphertext $C$ so far, with $|C| + len \le 2^{36} - 32$ (256-byte stack frame), it returns $0$, writes the plaintext XORed with the key stream at offset $|C|$ to `out`, and represents the ciphertext extended by those bytes, in `GcmView` form at a block boundary for the configuration `bulkCfg`. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_encrypt of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_encrypt_ok :
    publicOk "CRYPTO_gcm128_encrypt" (gcmCryptSpec true false 256 gcmRepAll) := by
  sorry

end AesGcmDebianAll
