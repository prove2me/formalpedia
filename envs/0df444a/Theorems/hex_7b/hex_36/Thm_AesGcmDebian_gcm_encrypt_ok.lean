-- Prove2me | Theorems.hex_7b.hex_36.Thm_AesGcmDebian_gcm_encrypt_ok
-- name    : AesGcmDebian.gcm_encrypt_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:39.496192+00:00
-- url     : https://prove2.me/theorems/7b369c4f-d876-5ccd-a7e1-708f181a5e6b
-- title:
--   CRYPTO_gcm128_encrypt encrypts the next piece of a message
-- statement:
--   `CRYPTO_gcm128_encrypt(ctx, in, out, len)` meets `gcmCryptSpec true false 176 gcmRep`: from a represented state with key, IV, AAD $A$ and ciphertext $C$ so far, with $|C| + len \le 2^{36} - 32$ (176-byte stack frame), it returns $0$, writes the plaintext XORed with the key stream at offset $|C|$ to `out`, and represents the ciphertext extended by those bytes, in `GcmView` form at a block boundary. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_encrypt of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_encrypt_ok :
    publicOk "CRYPTO_gcm128_encrypt" (gcmCryptSpec true false 176 gcmRep) := by
  sorry

end AesGcmDebian
